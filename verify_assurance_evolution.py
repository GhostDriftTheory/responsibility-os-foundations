#!/usr/bin/env python3
"""Finite, exact regressions for assurance evolution (Python 3.9+, stdlib only).

Run ``python3 verify_assurance_evolution.py`` for F01--F10.  The independent
finite oracles use primitive trajectories, direct compatible-world enumeration,
and Floyd--Warshall difference constraints.  They do not call the candidate
envelope to manufacture expected answers.  No random data or network is used.

``--audit-lean`` additionally requires the pinned Lean toolchain and a completed
``lake build --wfail``.  It creates a temporary audit input, checks declarations
and their transitive axioms, and removes the input.  It never accepts a missing
declaration, an empty audit list, a failed compiler, or an unapproved axiom.

The small fixtures are synthetic exact models, not deployment measurements.
Trusted source records, subject correspondence, and authority/closure registries
are explicit external inputs; their authenticity is not proved by this program.
An admissible counterexample refutes a universal guarantee, not a historical
incident.  The strong same-information baseline is allowed the same provenance,
directions and correlations.  Agreement is reported without a superiority claim.
"""

from collections import Counter
from dataclasses import dataclass, replace
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import argparse
import json
import re
import subprocess
import sys
import tempfile

_old_bytecode = sys.dont_write_bytecode
try:
    sys.dont_write_bytecode = True
    from verify_beacon_evidence import KERNEL_BOXES, KERNEL_TABLE, four_entries, solve_linear
    from verify_responsibility_handoff import (
        Boundary, Duty, End, Epoch, Facts, Handoff, Row, advance,
        certificate_verdict, local_table, max_plus,
    )
finally:
    sys.dont_write_bytecode = _old_bytecode


def require(condition, message):
    """Checks remain active under python -O."""
    if not condition:
        raise RuntimeError(message)


ACCEPT, REFUTE, UNKNOWN, REJECT = "accept", "refute", "unknown", "reject"
STATUSES = (ACCEPT, REFUTE, UNKNOWN, REJECT)
ACTIONS = tuple(range(11))
TAU = F(47996)
D = F(4788456054237, 25000000000000)
T_POS = ((F(1, 8), F(-1, 9600)), (F(-1, 9600), F(1, 8)))
T_NEG = ((F(-1, 8), F(-1, 9600)), (F(-1, 9600), F(-1, 8)))
T_CHANGED = ((F(1201, 9600), F(-1, 9600)), (F(-1, 9600), F(1201, 9600)))
CHANGED_MODEL = "beacon-two-step-changed"
MODEL_DELTA_PAYLOAD = "old-c=10;diag=1200-to-1201;input=48000-to-48096;bound=106;scale=9600"


def matvec(matrix, vector):
    require(all(len(row) == len(vector) for row in matrix), "matrix dimensions")
    return tuple(sum((a * b for a, b in zip(row, vector)), F(0)) for row in matrix)


def norm(vector):
    return max(map(abs, vector), default=F(0))


def row_norm(matrix):
    return max((sum(map(abs, row), F(0)) for row in matrix), default=F(0))


def trajectory(matrices, inputs, initial):
    require(len(matrices) == len(inputs), "trajectory horizon")
    states = [tuple(map(F, initial))]
    for matrix, forcing in zip(matrices, inputs):
        require(len(matrix) == len(forcing), "forcing dimension")
        states.append(tuple(x + u for x, u in zip(matvec(matrix, states[-1]), forcing)))
    return tuple(states)


def beacon_matrix_in_box(transition):
    """M = D(I-T), with the D and boxes of the public two-pulse fixture."""
    matrix = tuple(tuple(D * (int(i == j) - transition[i][j]) for j in range(2))
                   for i in range(2))
    return all(KERNEL_BOXES[abs(i - j)][0] <= matrix[i][j] <=
               KERNEL_BOXES[abs(i - j)][1] for i in range(2) for j in range(2))


def primitive_score(c):
    path = trajectory((T_POS, T_POS), ((F(c), F(0)), (F(0), F(5))), observed_zero_state(T_POS))
    return 9600 * norm(path[-1])


def primitive_changed_score():
    path = trajectory((T_CHANGED,) * 2, ((F(10), F(0)), (F(0), F(501, 100))),
                      observed_zero_state(T_CHANGED))
    return 9600 * norm(path[-1])


def observed_zero_state(transition):
    """Recover the concrete initial state from two exact primitive observations.

    This deliberately specific matrix case is an independently calculable
    witness for the general observation certificate used by the Lean bridge.
    """
    matrix = tuple(tuple(D * (int(i == j) - transition[i][j]) for j in range(2))
                   for i in range(2))
    require(matrix[0][0] * matrix[1][1] - matrix[0][1] * matrix[1][0] > 0,
            "primitive observation matrix is singular")
    state = tuple(solve_linear([list(row) for row in matrix], [F(0), F(0)]))
    require(matvec(matrix, state) == (F(0), F(0)), "initial observations not realized")
    return state


def directed(x, y):
    return F(max(x - y, 0))


def classify(bounds, threshold):
    """None means no established finite bound, never vacuous acceptance."""
    if bounds is None:
        return UNKNOWN
    lower, upper = bounds
    if lower > upper:
        return REJECT
    if upper <= threshold:
        return ACCEPT
    if threshold < lower:
        return REFUTE
    return UNKNOWN


@dataclass(frozen=True)
class Observation:
    name: str
    point: int
    lower: F
    upper: F
    support: frozenset


def active(observation, withdrawn):
    return observation.support.isdisjoint(withdrawn)


def envelope(observations, x, withdrawn=frozenset(), distance=directed):
    present = tuple(o for o in observations if active(o, withdrawn))
    if not present:
        return None
    require(all(o.lower <= o.upper for o in present), "malformed observation interval")
    require(all(a.lower <= b.upper + distance(b.point, a.point)
                for a in present for b in present), "inconsistent evidence")
    return (max(o.lower - distance(x, o.point) for o in present),
            min(o.upper + distance(o.point, x) for o in present))


def graph_oracle(points, observations, distance=directed):
    """Independent all-pairs shortest-path solver of f(v)-f(u)<=edge(u,v).

    One extra vertex has fixed value zero. Observation upper/lower bounds are
    graph edges to/from that vertex. No call to envelope or its extrema occurs.
    """
    size, zero = len(points) + 1, len(points)
    index = {point: i for i, point in enumerate(points)}
    graph = [[None] * size for _ in range(size)]
    for i in range(size):
        graph[i][i] = F(0)
    for i, x in enumerate(points):
        for j, y in enumerate(points):
            graph[i][j] = distance(x, y)
    for item in observations:
        i = index[item.point]
        for a, b, value in ((zero, i, item.upper), (i, zero, -item.lower)):
            graph[a][b] = value if graph[a][b] is None else min(graph[a][b], value)
    for k in range(size):
        for i in range(size):
            if graph[i][k] is None:
                continue
            for j in range(size):
                if graph[k][j] is not None:
                    candidate = graph[i][k] + graph[k][j]
                    if graph[i][j] is None or candidate < graph[i][j]:
                        graph[i][j] = candidate
    require(all(graph[i][i] >= 0 for i in range(size)), "inconsistent graph evidence")
    return {x: None if graph[zero][i] is None or graph[i][zero] is None
            else (-graph[i][zero], graph[zero][i]) for i, x in enumerate(points)}


def status_counts(statuses):
    counts = Counter(statuses)
    total = sum(counts.values())
    return {"population": total, "counts": {s: counts[s] for s in STATUSES},
            "fractions": {s: str(F(counts[s], total)) if total else "undefined"
                          for s in STATUSES}}


def fixtures_01_02():
    require(four_entries() == KERNEL_BOXES, "public numerical kernel changed")
    require(beacon_matrix_in_box(T_POS), "F01 outside public Beacon intervals")
    require(row_norm(T_POS) == F(1201, 9600) < F(1, 6), "F01 contraction")
    truth = {c: primitive_score(c) for c in ACTIONS}
    require(all(truth[c] == 48000 - c for c in ACTIONS), "F01 trajectory identity")
    safe = {c for c in ACTIONS if truth[c] <= TAU}
    require(safe == set(range(4, 11)) and truth[0] > TAU, "F01 monotonicity counterexample")
    observations = (
        Observation("zero", 0, truth[0], truth[0], frozenset(("A",))),
        Observation("ten", 10, truth[10], truth[10], frozenset(("B",))),
    )
    results, old_accept, old_refute, comparisons = [], set(), set(), 0
    for count in (1, 2):
        current = observations[:count]
        independent = graph_oracle(ACTIONS, current)
        statuses = {}
        for c in ACTIONS:
            bounds = envelope(current, c)
            require(bounds == independent[c], "F02 strong baseline disagreement")
            require(bounds[0] <= truth[c] <= bounds[1], "F02 false bound")
            statuses[c] = classify(bounds, TAU)
            require(statuses[c] != ACCEPT or c in safe, "F02 false accept")
            require(statuses[c] != REFUTE or c not in safe, "F02 false refute")
            comparisons += 1
        accepts = {c for c in ACTIONS if statuses[c] == ACCEPT}
        refutes = {c for c in ACTIONS if statuses[c] == REFUTE}
        require(old_accept <= accepts and old_refute <= refutes, "F02 nonmonotone knowledge")
        require(accepts.isdisjoint(refutes), "F02 overlapping judgments")
        old_accept, old_refute = accepts, refutes
        results.append(status_counts(statuses.values()))
    require(results[0]["counts"] == {ACCEPT: 0, REFUTE: 4, UNKNOWN: 7, REJECT: 0}, "F02 one sample")
    require(results[1]["counts"] == {ACCEPT: 7, REFUTE: 4, UNKNOWN: 0, REJECT: 0}, "F02 two samples")
    held_out = status_counts(classify(envelope(observations, c), TAU) for c in range(1, 10))
    require(held_out["counts"] == {ACCEPT: 6, REFUTE: 3, UNKNOWN: 0, REJECT: 0}, "F02 held-out split")
    # Extremal envelopes themselves satisfy every observation and every edge.
    # This is a finite check of the relaxed class, not of exact physical reachability.
    tight_checks = 0
    for count in (1, 2):
        bounds = {x: envelope(observations[:count], x) for x in ACTIONS}
        for side in (0, 1):
            candidate = {x: bounds[x][side] for x in ACTIONS}
            for a in ACTIONS:
                for b in ACTIONS:
                    require(candidate[b] - candidate[a] <= directed(a, b), "extremal not feasible")
                    tight_checks += 1
            for o in observations[:count]:
                require(o.lower <= candidate[o.point] <= o.upper, "extremal violates observation")
    # A separately enumerated relaxed function class checks that the interval
    # endpoints are achievable, without building candidate functions from them.
    small_observations = (
        Observation("small-left", 0, F(2), F(3), frozenset()),
        Observation("small-right", 2, F(0), F(2), frozenset()),
    )
    feasible = [values for values in product(range(4), repeat=3)
                if all(values[j] - values[i] <= directed(i, j) for i in range(3) for j in range(3))
                and all(o.lower <= values[o.point] <= o.upper for o in small_observations)]
    require(feasible, "small relaxed class unexpectedly empty")
    for point in range(3):
        exact = (min(v[point] for v in feasible), max(v[point] for v in feasible))
        require(envelope(small_observations, point) == exact, "enumerated relaxed-class optimum mismatch")
    require(envelope((), 0) is None and classify(None, TAU) == UNKNOWN, "empty observations accepted")
    malformed = (Observation("bad", 0, F(1), F(0), frozenset()),)
    contradictory = (Observation("left", 0, F(0), F(0), frozenset()),
                     Observation("right", 1, F(10), F(10), frozenset()))
    for items, expected in ((malformed, "malformed observation"), (contradictory, "inconsistent evidence")):
        try:
            envelope(items, 0)
        except RuntimeError as error:
            require(expected in str(error), "wrong evidence-rejection reason")
        else:
            raise RuntimeError("invalid evidence was accepted")
    return observations, {
        "F01": {"public_box_membership": True, "row_norm": str(row_norm(T_POS)),
                "safe_actions_wrongly_excluded_by_false_monotonicity": len(safe)},
        "F02": {"after_one_observation": results[0], "after_two_observations": results[1],
                "held_out_excluding_both_observed_points": held_out,
                "same_information_graph_comparisons": comparisons,
                "extremal_feasibility_edge_checks": tight_checks,
                "independently_enumerated_relaxed_functions": len(feasible),
                "empty_malformed_and_inconsistent_observations_checked": True, "false_decisions": 0},
    }


def dominates(a, b, lower, distance=directed, keep_support=True):
    if keep_support and not a.support <= b.support:
        return False
    return ((a.lower - b.lower >= distance(b.point, a.point)) if lower
            else (b.upper - a.upper >= distance(a.point, b.point)))


def compress(observations, lower, keep_support=True):
    """Remove only dominated evaluation terms; keep the original evidence tuple.

    Canonical input order breaks equivalences, preventing all members of a tie
    from being deleted. The procedure does not claim globally minimal storage.
    """
    result = []
    for j, b in enumerate(observations):
        removable = any(i != j and dominates(a, b, lower, keep_support=keep_support)
                        and (not dominates(b, a, lower, keep_support=keep_support) or i < j)
                        for i, a in enumerate(observations))
        if not removable:
            result.append(b)
    return tuple(result)


def compressed_envelope(lower_index, upper_index, x, withdrawn):
    lower = [o.lower - directed(x, o.point) for o in lower_index if active(o, withdrawn)]
    upper = [o.upper + directed(o.point, x) for o in upper_index if active(o, withdrawn)]
    return None if not lower or not upper else (max(lower), min(upper))


def powerset(values):
    return tuple(frozenset(c) for n in range(len(values) + 1) for c in combinations(values, n))


def fixtures_03_04(observations):
    middle = Observation("five", 5, F(47995), F(47995), frozenset(("A", "B")))
    original = observations + (middle,)
    lower, upper = compress(original, True), compress(original, False)
    require(middle not in lower and middle not in upper, "F03 middle term retained")
    checks = 0
    for withdrawn in powerset(("A", "B")):
        present = tuple(o for o in original if active(o, withdrawn))
        independent = graph_oracle(ACTIONS, present)
        for c in ACTIONS:
            before = envelope(original, c, withdrawn)
            after = compressed_envelope(lower, upper, c, withdrawn)
            require(before == after == independent[c], "F03 withdrawal changed compressed result")
            checks += 1
    require(envelope(original, 5, frozenset(("A", "B"))) is None, "F03 all evidence revoked")
    twins = (replace(middle, name="left", support=frozenset(("A",))),
             replace(middle, name="right", support=frozenset(("B",))))
    supported = (compress(twins, True), compress(twins, False))
    naive = (compress(twins, True, False), compress(twins, False, False))
    withdrawn = frozenset(("A",))
    correct = compressed_envelope(*supported, 5, withdrawn)
    wrong = compressed_envelope(*naive, 5, withdrawn)
    require(correct == (F(47995), F(47995)) and wrong is None, "F04 missing lost-alternative witness")
    require(classify(correct, TAU) == ACCEPT and classify(wrong, TAU) == UNKNOWN,
            "F04 numerical-only compression did not lose competence")
    return {
        "F03": {"original_evaluation_terms": 2 * len(original),
                "compressed_evaluation_terms": len(lower) + len(upper),
                "withdrawal_patterns": 4, "action_bound_comparisons": checks,
                "audit_observations_preserved": len(original)},
        "F04": {"support_aware_terms": sum(map(len, supported)),
                "numerical_only_terms": sum(map(len, naive)),
                "valid_alternative_preserved": True, "naive_result_after_withdrawal": UNKNOWN},
    }


def impulse_coefficients(matrices, dimension, output):
    """Derive input coefficients by independently exciting each time-coordinate."""
    coefficients = []
    for t in range(len(matrices)):
        forcing = [tuple(F(0) for _ in range(dimension)) for _ in matrices]
        forcing[t] = tuple(F(i == 0) for i in range(dimension))
        endpoint = trajectory(matrices, forcing, (F(0),) * dimension)[-1]
        coefficients.append(sum((a * b for a, b in zip(output, endpoint)), F(0)))
    return tuple(coefficients)


def fixture_05():
    require(beacon_matrix_in_box(T_NEG), "F05 outside public Beacon intervals")
    shared = [norm(trajectory((T_NEG, T_NEG), ((F(q), 0), (F(q), 0)), (0, 0))[-1])
              for q in range(9)]
    independent = [norm(trajectory((T_NEG, T_NEG), ((F(a), 0), (F(b), 0)), (0, 0))[-1])
                   for a, b in product(range(9), repeat=2)]
    require(max(shared) == 7 < F(15, 2) < max(independent) == 8, "F05 lost sharing counterexample")
    coefficients = impulse_coefficients((T_NEG, T_NEG), 2, (F(1), F(0)))
    require(coefficients == (F(-1, 8), F(1)), "F05 impulse coefficients")
    grouped = sum(coefficients, F(0))
    require(max(grouped, 0) == F(7, 8) and sum(max(x, 0) for x in coefficients) == 1,
            "F05 time coefficients must be summed before taking positive parts")
    signed_checks = 0
    for coeffs in product(range(-2, 3), repeat=3):
        for increments in product(range(4), repeat=3):
            value = sum(c * h for c, h in zip(coeffs, increments))
            lo = -3 * sum(max(-c, 0) for c in coeffs)
            hi = 3 * sum(max(c, 0) for c in coeffs)
            require(lo <= value <= hi, "signed influence bound")
            signed_checks += 1
    # Asymmetric coordinate distances satisfy directed triangles on this grid.
    grid = tuple(product(range(3), repeat=2))
    weights = ((F(1), F(2)), (F(3), F(0)))
    def metric(x, y):
        return sum((p * max(b - a, 0) + n * max(a - b, 0)
                    for (p, n), a, b in zip(weights, x, y)), F(0))
    triangle_checks = 0
    for x, y, z in product(grid, repeat=3):
        require(metric(x, x) == 0 and metric(x, y) >= 0 and
                metric(x, z) <= metric(x, y) + metric(y, z), "directed triangle")
        triangle_checks += 1
    return {"F05": {"shared_worlds": len(shared), "independent_worlds": len(independent),
                    "shared_maximum": str(max(shared)), "after_sharing_withdrawal_maximum": str(max(independent)),
                    "derived_time_coefficients": list(map(str, coefficients)),
                    "signed_bound_checks": signed_checks, "directed_triangle_checks": triangle_checks}}


@dataclass(frozen=True)
class Anchor:
    subject: str
    principle: str
    version: int


@dataclass(frozen=True)
class Context:
    domain: str
    anchor: Anchor
    action: str
    quantity: str
    unit: str
    threshold: F
    model: str
    action_parameter: int = 10
    calibration: str = "calibration/1"
    rules: int = 1
    owner: str = "assurance-team"
    generation: int = 0
    valid_at: int = 0


@dataclass(frozen=True)
class Source:
    identifier: str
    revision: int
    body: tuple
    trusted: bool = True
    live: bool = True


@dataclass(frozen=True)
class Certificate:
    context: Context
    view: tuple
    bounds: object
    status: str
    worlds: tuple
    reason: str


def source_map(sources):
    require(len({s.identifier for s in sources}) == len(sources), "duplicate source identifier")
    return {s.identifier: s for s in sources}


DEPENDENCIES = {
    "physical": frozenset(("identity", "physical-model", "sensor-A", "sensor-B", "model-delta")),
    "ai": frozenset(("identity", "ai-model", "ai-observation")),
    "cyber": frozenset(("identity", "cyber-model", "scope")),
    "auxiliary": frozenset(("identity", "auxiliary-model")),
}
MODELS = {"physical": ("beacon-two-state", "state-norm", "state-unit"),
          "ai": ("scalar-half-two-step", "scaled-intervention-difference", "four-times-effect-unit"),
          "cyber": ("discrete-operation", "forbidden-erase", "violation-count"),
          "auxiliary": ("one-point", "constant", "aux-unit")}


def projection(context, sources):
    return (context, tuple(sorted((s for s in sources if s.identifier in DEPENDENCIES[context.domain]),
                                  key=lambda s: s.identifier)))


def scalar_ai_effect(forcings):
    matrices = (((F(1, 2),),),) * 2
    baseline = trajectory(matrices, ((0,), (0,)), (0,))
    intervention = trajectory(matrices, tuple((F(a),) for a in forcings), (0,))
    return 4 * norm(tuple(a - b for a, b in zip(intervention[-1], baseline[-1])))


def issue_local(context, sources):
    """Domain-specific primitive semantics, then one shared bound contract.

    Local views include every relevant record's complete content and version.
    External trust is a declared boundary, not a cryptographic verifier. There
    are deliberately different worlds, units, models, and score functions.
    """
    view = projection(context, sources)
    # Interpretation reads only the domain projection. Unrelated malformed
    # records cannot silently become a dependency of this local evaluator.
    # Duplicate identifiers inside the relevant view violate its input schema.
    records = source_map(view[1])
    def reject(reason):
        return Certificate(context, view, None, REJECT, (), reason)
    def live(name):
        value = records.get(name)
        return value if value and value.revision == 1 and value.trusted and value.live else None
    expected_model, expected_quantity, expected_unit = MODELS[context.domain]
    changed_model = context.domain == "physical" and context.model == CHANGED_MODEL
    if ((context.quantity, context.unit) != (expected_quantity, expected_unit) or
            (context.model != expected_model and not changed_model) or
            context.calibration != "calibration/1"):
        return reject("unsupported local semantics")
    identity = live("identity")
    if identity is None or identity.body != (context.anchor.subject,):
        return reject("subject correspondence not established")
    model = live(context.domain + "-model")
    if model is None or model.body != (context.model,):
        return reject("local model premise unavailable")
    if context.domain == "physical":
        if type(context.action_parameter) is not int or context.action_parameter not in ACTIONS:
            return reject("physical action outside certified range")
        observations = []
        for name, support in (("sensor-A", "A"), ("sensor-B", "B")):
            observation = live(name)
            if observation is not None:
                if (len(observation.body) != 3 or type(observation.body[0]) is not int or
                        observation.body[0] not in ACTIONS or
                        any(type(v) is not int and not isinstance(v, F) for v in observation.body[1:])):
                    return reject("malformed physical observation")
                point, lo, hi = observation.body
                if not lo <= primitive_score(point) <= hi:
                    return reject("observation contradicts the declared primitive model")
                observations.append(Observation(name, point, F(lo), F(hi), frozenset((support,))))
        # Derived midpoint is deliberately redundant; its proof support is the
        # union A+B, not a new independent observation. Evaluation terms are
        # compressed but the complete source records remain in the view.
        if len(observations) == 2:
            midpoint = envelope(observations, 5)
            observations.append(Observation("derived-five", 5, *midpoint, frozenset(("A", "B"))))
        lower, upper = compress(observations, True), compress(observations, False)
        raw = compressed_envelope(lower, upper, context.action_parameter, frozenset())
        bounds = None if raw is None else tuple(x / 9600 for x in raw)
        # A concrete primitive trajectory at every action witnesses consistency.
        # This model is more specific than the directed-Lipschitz relaxation;
        # the evidence procedure does not claim physical-model optimality.
        witness = tuple(primitive_score(c) for c in ACTIONS)
        actual_score = witness[context.action_parameter] / 9600
        worlds = (witness,)
        if changed_model:
            delta_record = live("model-delta")
            if (context.action_parameter != 10 or delta_record is None or delta_record.revision != 1 or
                    delta_record.body != (MODEL_DELTA_PAYLOAD,)):
                return reject("certified model correspondence and change bound unavailable")
            # Existing samples retain their OLD-model meaning. The recognized
            # transfer certificate connects those samples to this NEW model.
            # Derive its budget from row mismatch, reference bound and forcing.
            require(beacon_matrix_in_box(T_CHANGED), "changed model outside Beacon boxes")
            delta = row_norm(tuple(tuple(T_CHANGED[i][j] - T_POS[i][j] for j in range(2))
                                   for i in range(2)))
            change_budget = delta * 10 + F(1, 100)
            require(change_budget == F(106, 9600), "model transfer payload disagrees with recurrence")
            if bounds is not None:
                bounds = (bounds[0] - change_budget, bounds[1] + change_budget)
            actual_score = primitive_changed_score() / 9600
            worlds = ((witness, primitive_changed_score()),)
        if bounds is not None:
            require(bounds[0] <= actual_score <= bounds[1],
                    "physical envelope did not enclose its primitive witness")
        return Certificate(context, view, bounds, classify(bounds, context.threshold), worlds,
                           "directed evidence bound" if bounds is not None else "no active observation")
    elif context.domain == "ai":
        observation = live("ai-observation")
        if observation is None:
            return reject("intervention magnitude not certified")
        if len(observation.body) != 1 or type(observation.body[0]) is not int or observation.body[0] < 0:
            return reject("malformed intervention bound")
        scale = observation.body[0]
        worlds = tuple(product(range(-scale, scale + 1), repeat=2))
        # Candidate uses the general paired recurrence. The finite oracle uses
        # independently chosen signed inputs at both times and direct paths.
        radius = F(0)
        for _ in range(2):
            radius = F(1, 2) * radius + scale
        bounds = (F(0), 4 * radius)
        values = [scalar_ai_effect(inputs) for inputs in worlds]
        require(values and bounds == (min(values), max(values)), "AI finite oracle/bound mismatch")
        return Certificate(context, view, bounds, classify(bounds, context.threshold), worlds,
                           "two-path input-difference bound")
    elif context.domain == "cyber":
        worlds = list(product((False, True), ("read", "write", "erase")))
        scope = live("scope")
        if scope is not None:
            if scope.body != ("sandbox-active",):
                return reject("unrecognized scope assertion")
            worlds = [world for world in worlds if world[0]]
        def execute_sandbox(world):
            enabled, request = world
            return None if enabled and request == "erase" else request
        values = [F(execute_sandbox(world) == "erase") for world in worlds]
    else:
        worlds, values = [()], [F(0)]
    if not worlds:
        return reject("no compatible world")
    bounds = (min(values), max(values))
    return Certificate(context, view, bounds, classify(bounds, context.threshold), tuple(worlds), "finite bounds")


def default_contexts(generation=0):
    anchor = Anchor("shared-subject", "preserve declared legitimate action", 1)
    limits = {"physical": TAU / 9600, "ai": F(12), "cyber": F(0)}
    return tuple(Context(domain, anchor, "execute-declared-action", quantity, unit, limits[domain], model,
                         generation=generation, valid_at=generation)
                 for domain, (model, quantity, unit) in MODELS.items() if domain != "auxiliary")


def default_sources():
    return tuple(Source(domain + "-model", 1, (MODELS[domain][0],)) for domain in MODELS) + (
        Source("identity", 1, ("shared-subject",)), Source("sensor-A", 1, (0, 48000, 48000)),
        Source("sensor-B", 1, (10, 47990, 47990)), Source("ai-observation", 1, (2,)),
        Source("scope", 1, ("sandbox-active",)),
    )


def issue_all(contexts, sources):
    return tuple(issue_local(c, sources) for c in contexts)


def verify_all(packet, contexts, sources):
    return packet == issue_all(contexts, sources)


def refresh_verified(old_packet, old_contexts, old_sources, new_contexts, new_sources):
    """Reuse verified local objects on complete equal views; check via full oracle.

    The oracle equality below is validation work, not a runtime-cost benchmark.
    """
    require(verify_all(old_packet, old_contexts, old_sources), "unverified cached packet")
    old = {p.context.domain: p for p in old_packet}
    refreshed, reused, recomputed = [], [], []
    for context in new_contexts:
        previous = old.get(context.domain)
        if previous is not None and previous.view == projection(context, new_sources):
            refreshed.append(previous)
            reused.append(context.domain)
        else:
            refreshed.append(issue_local(context, new_sources))
            recomputed.append(context.domain)
    refreshed = tuple(refreshed)
    require(refreshed == issue_all(new_contexts, new_sources), "local reuse/full recomputation disagree")
    return refreshed, tuple(reused), tuple(recomputed)


def changed_source(sources, identifier, **changes):
    require(any(s.identifier == identifier for s in sources), "source absent")
    return tuple(replace(s, **changes) if s.identifier == identifier else s for s in sources)


def model_change_sources(sources):
    return changed_source(sources, "physical-model", body=(CHANGED_MODEL,)) + (
        Source("model-delta", 1, (MODEL_DELTA_PAYLOAD,)),)


def fixture_06():
    contexts, sources = default_contexts(), default_sources()
    old_packet = issue_all(contexts, sources)
    equality = (F(47995), F(47995))
    require(classify(equality, F(47995)) == ACCEPT and classify(equality, F(47994)) == REFUTE,
            "F06 threshold equality convention")
    rules = tuple(replace(c, threshold=c.threshold - F(1, 100), rules=2) if c.domain == "physical"
                  else c for c in contexts)
    revised, reused, rebuilt = refresh_verified(old_packet, contexts, sources, rules, sources)
    require(not verify_all(old_packet, rules, sources), "F06 stale rule packet accepted")
    require(revised[0].bounds == old_packet[0].bounds and revised[0].status == REFUTE and
            set(reused) == {"ai", "cyber"} and rebuilt == ("physical",), "F06 rule-only reuse")
    # Compute a model/environment mismatch budget from primitive paths and row
    # norms. This is not an externally asserted delta or a truth-label cache.
    new_matrix = tuple(tuple(T_POS[i][j] + (F(1, 9600) if i == j else 0)
                             for j in range(2)) for i in range(2))
    old_inputs, new_inputs = ((F(10), 0), (0, F(5))), ((F(10), 0), (0, F(501, 100)))
    old_path = trajectory((T_POS,) * 2, old_inputs, (0, 0))
    new_path = trajectory((new_matrix,) * 2, new_inputs, (0, 0))
    mismatch = row_norm(tuple(tuple(new_matrix[i][j] - T_POS[i][j] for j in range(2))
                             for i in range(2)))
    budget = F(0)
    for t in range(2):
        forcing = norm(tuple(a - b for a, b in zip(new_inputs[t], old_inputs[t])))
        budget = row_norm(new_matrix) * budget + mismatch * norm(old_path[t]) + forcing
        require(norm(tuple(a - b for a, b in zip(new_path[t + 1], old_path[t + 1]))) <= budget,
                "F06 paired recurrence invalid")
    old_score, new_score = norm(old_path[-1]), norm(new_path[-1])
    widened = (old_score - budget, old_score + budget)
    require(widened[0] <= new_score <= widened[1], "F06 transfer did not enclose changed score")
    require(classify((old_score, old_score), TAU / 9600) == ACCEPT and
            classify((new_score, new_score), TAU / 9600) == REFUTE and
            classify(widened, TAU / 9600) == UNKNOWN, "F06 naive reuse counterexample")
    fresh = (max(widened[0], new_score), min(widened[1], new_score))
    require(classify(fresh, TAU / 9600) == REFUTE, "F06 new evidence intersection")
    changed_contexts = (replace(contexts[0], model=CHANGED_MODEL),) + contexts[1:]
    changed_sources = model_change_sources(sources)
    changed_packet = issue_all(changed_contexts, changed_sources)
    require(changed_packet[0].bounds == widened and changed_packet[0].status == UNKNOWN and
            not verify_all(old_packet, changed_contexts, changed_sources), "F06 actual changed-model packet")
    relaxed_contexts = (replace(changed_contexts[0], rules=2, threshold=F(48100, 9600)),) + contexts[1:]
    require(issue_all(relaxed_contexts, changed_sources)[0].status == ACCEPT, "F06 new rule with widened interval")
    missing_delta = tuple(s for s in changed_sources if s.identifier != "model-delta")
    require(issue_all(changed_contexts, missing_delta)[0].status == REJECT, "F06 uncertified model transfer accepted")
    # Matching an anchor alone is insufficient for every listed binding change.
    rejected = []
    mutations = {
        "uncertified-model": {"model": "unproved-new-model"},
        "new-quantity": {"quantity": "first-coordinate"},
        "unit": {"unit": "different-unit"},
        "calibration": {"calibration": "calibration/2"},
        "generation": {"generation": 1},
        "owner": {"owner": "new-owner"},
        "time": {"valid_at": 1},
        "action-parameter": {"action_parameter": 9},
        "subject": {"anchor": replace(contexts[0].anchor, subject="another-subject")},
        "anchor": {"anchor": replace(contexts[0].anchor, principle="different-principle", version=2)},
    }
    for name, change in mutations.items():
        current = (replace(contexts[0], **change),) + contexts[1:]
        require(not verify_all(old_packet, current, sources), "F06 stale binding accepted: " + name)
        rejected.append(name)
    fresh_bad_calibration = (replace(contexts[0], calibration="calibration/2"),) + contexts[1:]
    require(issue_all(fresh_bad_calibration, sources)[0].status == REJECT,
            "F06 fresh unsupported calibration accepted")
    unrecognized_model_revision = changed_source(sources, "physical-model", revision=2)
    require(issue_all(contexts, unrecognized_model_revision)[0].status == REJECT,
            "F06 unknown evidence revision silently interpreted")
    old_summary = lambda state: max(state)
    left, right = (2, 1), (1, 2)
    require(old_summary(left) == old_summary(right) and left[0] != right[0],
            "F06 new question must distinguish old summary fiber")
    return {"F06": {"threshold_only_changed_domains": list(rebuilt),
                    "derived_model_change_budget": str(budget),
                    "old_score": str(old_score), "new_score": str(new_score),
                    "widened_status": UNKNOWN, "fresh_intersection_status": REFUTE,
                    "changed_model_packet_checked": True,
                    "new_threshold_for_changed_model_acceptance": "48100/9600",
                    "stale_binding_variants_rejected": rejected,
                    "fresh_unsupported_calibration_and_model_revision_rejected": True,
                    "new_question_counterexample": True}}


def fixture_07():
    checks, populations = 0, []
    for bit_count in (0, 1, 3, 6):
        states = tuple(product((0, 1), repeat=bit_count))
        for z, bits in product(range(3), states):
            feature_score, radius = F(4) + F(z, 10), F(1, 10)
            residual = F(0) if not bits else radius * F(2 * sum(bits) - bit_count, bit_count)
            actual = feature_score + residual
            require(feature_score - radius <= actual <= feature_score + radius, "F07 residual enclosure")
            require(classify((feature_score - radius, feature_score + radius), F(9, 2)) == ACCEPT,
                    "F07 feature certificate")
            checks += 1
        populations.append({"nuisance_bits": bit_count, "raw_worlds": 3 * len(states), "feature_states": 3})
    require(classify((F(4) - 1, F(4) + 1), F(9, 2)) == UNKNOWN, "F07 larger residual must cause hold")
    information = []
    for bits in range(7):
        answers = {tuple(x[i] for i in range(bits)) for x in product((0, 1), repeat=bits)}
        require(len(answers) == 2 ** bits, "F07 independent questions lost distinctions")
        minimum = (len(answers) - 1).bit_length()
        require(minimum == bits, "F07 finite information bound")
        information.append({"independent_queries": bits, "distinct_answer_vectors": len(answers),
                            "minimum_fixed_code_bits": minimum})
    require(sum((1, 0)) == sum((0, 1)) and (1, 0)[0] != (0, 1)[0], "F07 coarse summary counterexample")
    return {"F07": {"residual_world_checks": checks, "scale_cases": populations,
                    "larger_residual_status": UNKNOWN, "finite_information_counts": information,
                    "raw_record_storage_or_feature_acquisition_cost_bounded": False}}


def fixture_08():
    contexts, sources = default_contexts(), default_sources()
    old = issue_all(contexts, sources)
    require(all(c.status == ACCEPT and c.worlds for c in old), "F08 inhabited heterogeneous positive case")
    cases = {}
    for name, changed in (
        ("local-cyber-withdrawal", changed_source(sources, "scope", live=False)),
        ("shared-identity-withdrawal", changed_source(sources, "identity", live=False)),
        ("one-alternative-observation-withdrawn", changed_source(sources, "sensor-A", live=False)),
        ("all-physical-observations-withdrawn", changed_source(changed_source(sources, "sensor-A", live=False),
                                                              "sensor-B", live=False)),
    ):
        refreshed, reused, recomputed = refresh_verified(old, contexts, sources, contexts, changed)
        statuses = tuple(c.status for c in refreshed)
        if name == "local-cyber-withdrawal":
            require(recomputed == ("cyber",) and statuses == (ACCEPT, ACCEPT, UNKNOWN), "F08 local failure spread")
        if name == "shared-identity-withdrawal":
            require(len(recomputed) == 3 and statuses == (REJECT,) * 3, "F08 shared dependency hidden")
        if name == "one-alternative-observation-withdrawn":
            require(refreshed[0].status == ACCEPT and refreshed[0].bounds == old[0].bounds,
                    "F08 alternative support not used")
        if name == "all-physical-observations-withdrawn":
            require(refreshed[0].status == UNKNOWN, "F08 withdrawal cannot keep exact observation")
        cases[name] = {"recomputed_domains": list(recomputed), "reused_domains": list(reused),
                       "statuses": dict(zip((c.domain for c in contexts), statuses))}
    local_rule = (replace(contexts[0], rules=2, threshold=F(4)),) + contexts[1:]
    _, reused, recomputed = refresh_verified(old, contexts, sources, local_rule, sources)
    require(recomputed == ("physical",) and set(reused) == {"ai", "cyber"}, "F08 local rule polluted global binding")
    model, quantity, unit = MODELS["auxiliary"]
    extra = Context("auxiliary", contexts[0].anchor, "other-action", quantity, unit, F(0), model)
    added, reused, recomputed = refresh_verified(old, contexts, sources, contexts + (extra,), sources)
    require(added[:3] == old and len(reused) == 3 and recomputed == ("auxiliary",), "F08 adding domain changed old proofs")
    # Explicitly contradictory restrictions produce rejection, never no-case success.
    inconsistent = changed_source(sources, "sensor-B", body=(10, 0, 0))
    require(issue_all(contexts, inconsistent)[0].status == REJECT, "F08 empty compatible set accepted")
    # Local model names and score types are distinct, beyond domain relabeling.
    require(len({c.context.model for c in old}) == 3 and len({c.context.unit for c in old}) == 3,
            "F08 models not heterogeneous")
    require(old[1].bounds == (F(0), F(12)) and old[2].bounds == (F(0), F(0)),
            "F08 primitive intervention/authorization semantics")
    require(classify(old[1].bounds, F(11)) == UNKNOWN and scalar_ai_effect((2, 2)) == 12,
            "F08 a possible bad trajectory must not mean all trajectories fail")
    return {"F08": {"mutation_cases": cases, "new_domain_recomputed": list(recomputed),
                    "original_domains_reused_after_addition": len(reused),
                    "empty_compatible_set_rejected": True,
                    "status_counts_for_original_positive_packet": status_counts(c.status for c in old)}}


def fixture_09():
    joint = ((1, 0), (0, 1))
    true_maximum = max(sum(x) for x in joint)
    independent = max(a for a, _ in joint) + max(b for _, b in joint)
    left = tuple(Row(k, a) for k, (a, _) in enumerate(joint))
    right = tuple(Row(k, b) for k, (_, b) in enumerate(joint))
    keyed = max_plus(local_table(left), local_table(right), False, (0, 1))
    require(keyed == true_maximum == 1 and independent == 2, "F09 lost joint correlation")
    empty = max_plus({}, {}, False, ())
    require(empty is None and classify(None, F(0)) != ACCEPT, "F09 empty world guarantee")
    certificates = issue_all(default_contexts(), default_sources())
    def sum_same_unit(items):
        if not items or len({x.context.unit for x in items}) != 1 or any(x.bounds is None for x in items):
            return None
        return sum((x.bounds[1] for x in items), F(0))
    require(sum_same_unit(certificates) is None, "F09 physically different units added")
    return {"F09": {"joint_worlds": len(joint), "exact_joint_maximum": true_maximum,
                    "independent_marginal_upper": independent, "existing_keyed_handoff": keyed,
                    "empty_and_mixed_units_rejected": True}}


@dataclass(frozen=True)
class Credential:
    role: str
    context: tuple
    attested: bool = True
    live: bool = True


ROLES = ("attribution", "authority", "approval", "authenticity", "execution", "effect")


def action_binding(contexts):
    first = contexts[0]
    binding = (first.anchor, first.action, first.owner, first.generation, first.valid_at)
    require(all((c.anchor, c.action, c.owner, c.generation, c.valid_at) == binding for c in contexts),
            "joint operation context mismatch")
    return binding


def receipt_binding(contexts, sources):
    action_binding(contexts)
    return (tuple(contexts), tuple(sorted(sources, key=lambda s: s.identifier)))


def credentials_for(contexts, sources):
    return tuple(Credential(role, receipt_binding(contexts, sources)) for role in ROLES)


def new_duties(packet):
    """Full context/evidence text remains in the obligation's source identity."""
    return frozenset(Duty(c.context.anchor.subject, c.context.generation, c.context.owner,
                          "review:" + c.context.domain + ":" + repr(c.view))
                     for c in packet if c.status != ACCEPT)


def receive(packet, contexts, sources, epoch, credentials, boundary):
    if not verify_all(packet, contexts, sources) or epoch.number != contexts[0].generation:
        return None
    binding = receipt_binding(contexts, sources)
    def credential(role):
        matches = [c for c in credentials if c.role == role]
        return len(matches) == 1 and matches[0].context == binding and matches[0].attested and matches[0].live
    required = new_duties(packet)
    enrolled = replace(epoch, open_duties=epoch.open_duties | required)
    complete = all(c.status == ACCEPT for c in packet)
    facts = Facts(credential("attribution"),
                  credential("authority") and credential("approval") and credential("authenticity"),
                  credential("execution"), credential("effect"), bool(enrolled.open_duties))
    stages = certificate_verdict(F(not complete), F(0), facts, boundary)
    return stages, enrolled


def advance_current(history, proposal, packet, contexts, sources, handoffs, endings):
    if (not verify_all(packet, contexts, sources) or proposal.number != contexts[0].generation or
            not new_duties(packet) <= proposal.open_duties):
        return None
    return advance(history, proposal, handoffs, endings)


def fixture_10(observations):
    # One physical evidence chain: primitive Beacon model -> directional
    # observations -> withdrawal-safe index -> new bound -> local reception.
    contexts, sources = default_contexts(), default_sources()
    packet = issue_all(contexts, sources)
    middle = Observation("five", 5, primitive_score(5), primitive_score(5), frozenset(("A", "B")))
    history_observations = observations + (middle,)
    lower, upper = compress(history_observations, True), compress(history_observations, False)
    physical = compressed_envelope(lower, upper, 10, frozenset())
    require(tuple(x / 9600 for x in physical) == packet[0].bounds, "F10 evidence chain disconnected")
    epoch, ready = Epoch(0, frozenset()), Boundary(True, True, True, "PASS")
    credentials = credentials_for(contexts, sources)
    positive = receive(packet, contexts, sources, epoch, credentials, ready)
    require(positive[0] == (True, True, True) and not positive[1].open_duties, "F10 positive closure")
    unseen_contexts = (replace(contexts[0], action_parameter=5),) + contexts[1:]
    unseen_packet = issue_all(unseen_contexts, sources)
    unseen_bounds = compressed_envelope(lower, upper, 5, frozenset())
    require(tuple(x / 9600 for x in unseen_bounds) == unseen_packet[0].bounds and
            receive(unseen_packet, unseen_contexts, sources, epoch,
                    credentials_for(unseen_contexts, sources), ready)[0][2],
            "F10 unseen action evidence did not reach actual reception")
    # The very same learned/pruned evidence is transferred to the changed
    # primitive model, delivered under a fresh binding, and creates a real duty.
    changed_contexts = (replace(contexts[0], model=CHANGED_MODEL),) + contexts[1:]
    changed_sources = model_change_sources(sources)
    changed_packet = issue_all(changed_contexts, changed_sources)
    changed_received = receive(changed_packet, changed_contexts, changed_sources, epoch,
                               credentials_for(changed_contexts, changed_sources), ready)
    require(changed_received is not None and not changed_received[0][2] and
            len(changed_received[1].open_duties) == 1, "F10 changed model bypassed review enrollment")
    new_rule = (replace(changed_contexts[0], rules=2, threshold=F(48100, 9600)),) + contexts[1:]
    new_packet = issue_all(new_rule, changed_sources)
    require(all(c.status == ACCEPT for c in new_packet), "F10 changed model/new rule not certified")
    require(not receive(new_packet, new_rule, changed_sources, changed_received[1],
                        credentials_for(new_rule, changed_sources), ready)[0][2],
            "F10 changing the rule erased an already enrolled duty")
    model_duty = next(iter(changed_received[1].open_duties))
    model_end = End(model_duty, "external-verified-model-review-close")
    model_closed = Epoch(1, frozenset(), (), (model_end,))
    model_history = advance((changed_received[1],), model_closed, {}, {model_end.token: (model_duty, 1)})
    require(model_history is not None, "F10 model-review endpoint not authorized")
    final_contexts = tuple(replace(c, generation=1, valid_at=1) for c in new_rule)
    final_packet = issue_all(final_contexts, changed_sources)
    require(receive(final_packet, final_contexts, changed_sources, model_closed,
                    credentials_for(final_contexts, changed_sources), ready)[0][2],
            "F10 changed model/new rule/fresh receipt did not close")
    blocked = []
    for role in ROLES:
        for mutation in ("absent", "false", "wrong-subject", "expired"):
            altered = tuple(c for c in credentials if mutation != "absent" or c.role != role)
            altered = tuple(replace(c, attested=False) if c.role == role and mutation == "false" else
                            replace(c, context=("wrong",)) if c.role == role and mutation == "wrong-subject" else
                            replace(c, live=False) if c.role == role and mutation == "expired" else c
                            for c in altered)
            outcome = receive(packet, contexts, sources, epoch, altered, ready)
            require(outcome is not None and not outcome[0][2], "F10 credential bypass " + role + mutation)
            blocked.append(role + "/" + mutation)
    for state in ("FAIL", "PENDING"):
        require(not receive(packet, contexts, sources, epoch, credentials,
                            replace(ready, resource_check=state))[0][2], "F10 resource gate bypass")
    unresolved = Duty(contexts[0].anchor.subject, 0, "prior-owner", "prior-review")
    require(not receive(packet, contexts, sources, Epoch(0, frozenset((unresolved,))), credentials, ready)[0][2],
            "F10 inherited obligation erased by numerical fit")
    replays = 0
    for altered_sources in (changed_source(sources, "sensor-A", revision=2),
                            changed_source(sources, "sensor-A", body=(0, 0, 0)),
                            changed_source(sources, "physical-model", body=("tampered-model",))):
        require(receive(packet, contexts, altered_sources, epoch, credentials, ready) is None,
                "F10 old evidence packet accepted")
        replays += 1
    next_contexts = default_contexts(1)
    require(receive(packet, next_contexts, sources, Epoch(1, frozenset()), credentials, ready) is None,
            "F10 old generation accepted")
    replays += 1
    withdrawn = changed_source(sources, "scope", live=False)
    next_packet = issue_all(next_contexts, withdrawn)
    required = new_duties(next_packet)
    require(len(required) == 1 and next_packet[0].status == next_packet[1].status == ACCEPT,
            "F10 local failure lost independent proofs")
    refused_closure = receive(next_packet, next_contexts, withdrawn, Epoch(1, frozenset()),
                             credentials_for(next_contexts, withdrawn), ready)
    require(not refused_closure[0][2] and refused_closure[1].open_duties == required,
            "F10 generated duty not actually enrolled")
    # Reuse the repository's actual lineage checker, including a historical
    # authorized closure and the new review's transfer and eventual closure.
    start = (Epoch(0, frozenset((unresolved,))),)
    original_end = End(unresolved, "external-verified-prior-close")
    endings = {original_end.token: (unresolved, 1)}
    first = Epoch(1, required, (), (original_end,))
    continued = advance_current(start, first, next_packet, next_contexts, withdrawn, {}, endings)
    require(continued == start + (first,), "F10 initial enrollment/closure bridge")
    missing = replace(first, open_duties=frozenset())
    require(advance(start, missing, {}, endings) is not None and
            advance_current(start, missing, next_packet, next_contexts, withdrawn, {}, endings) is None,
            "F10 new obligation omission not detected")
    source = next(iter(required))
    target = replace(source, generation=2, owner="successor-team")
    route = Handoff(source, frozenset((target,)), "external-verified-transfer")
    routes = {route.token: (source, route.targets)}
    second = Epoch(2, frozenset((target,)), (route,))
    moved = advance(continued, second, routes, endings)
    require(moved == continued + (second,), "F10 accepted transfer missing")
    require(advance(continued, second, {}, endings) is None, "F10 unauthorized transfer")
    require(advance(continued, replace(second, open_duties=frozenset()), routes, endings) is None,
            "F10 obligation disappearance")
    ending = End(target, "external-verified-review-complete")
    final = Epoch(3, frozenset(), (), (ending,))
    all_endings = {**endings, ending.token: (target, 3)}
    completed = advance(moved, final, routes, all_endings)
    require(completed == moved + (final,), "F10 terminal endpoint")
    require(completed[0] == start[0] and completed[1].ends == (original_end,) and
            completed[1].open_duties == required, "F10 old history rewritten")
    return {"F10": {"complete_positive_closure": True,
                    "unobserved_action_five_reaches_receipt": True,
                    "same_evidence_changed_model_and_fresh_rule_receipt": True,
                    "model_change_review_history_epochs": len(model_history),
                    "independent_credential_failures_blocked": len(blocked),
                    "resource_failures_blocked": 2, "stale_or_tampered_packets_rejected": replays,
                    "new_review_duties_enrolled": len(required), "accepted_history_epochs": len(completed),
                    "unauthorized_transfer_and_lost_duties_rejected": True,
                    "historical_endpoint_preserved": True}}


# Final declaration names are maintained with the Lean module, not inferred
# from successful output. A missing or renamed entry makes --audit-lean fail.
_CORE_AUDIT = (
    "checkedReview_sound", "checkedReview_rejects", "compatible_decisions_disjoint",
    "two_sided_refinement", "widen_sound", "intersect_sound", "envelope_sound",
    "fits_implies_consistent", "envelope_ordered", "envelope_extremal", "envelope_refines",
    "envelope_two_sided_growth", "signed_increment_bound", "signed_group_bound",
    "shared_positive_bound", "oneDist_triangle", "signed_responses_influenced",
    "signed_response_envelope_sound", "checkedEnvelope_rejects_inconsistent", "checkedEnvelope_sound",
    "dominance_transitive", "dominance_survives", "dominance_bounds", "upper_dominance",
    "prune_subset", "prune_covers", "prune_preserves_queries", "prune_preserves_bound",
    "query_complete_summary", "omitted_query_impossible", "all_bit_queries_require_injection",
    "two_bits_still_insufficient", "feature_table_size", "feature_residual_sound",
    "informative_observations_stop", "CompressionCounterexample.numeric_only_deletion_loses_backup",
    "CompressionCounterexample.supported_pruning_keeps_backup",
)
_BEACON_AUDIT = (
    "diagonal_value", "matrix_in_boxes", "derived_contraction", "primitive_trajectory",
    "terminal_score", "score_direction", "admissible_iff", "decreasing_counterexample",
    "observed_zero_initial", "observed_terminal", "changed_matrix_in_boxes",
    "operator_representation", "changed_primitive_trajectory", "model_change_coordinate_bound",
    "model_change_score_bound", "naive_model_reuse_fails", "sharing_matrix_in_boxes",
    "sharing_primitive_trajectory", "shared_response_safe", "sharing_withdrawal_counterexample",
)
_INTEGRATION_AUDIT = (
    "physical_interval_sound", "certified_physical_interval_sound", "ai_score_bound", "cyber_interval_sound",
    "ready_models_inhabited", "issued_nonempty",
    "threshold_change_preserves_interval", "stale_packet_rejected", "local_projection_suffices",
    "reused_verified_equals_full", "refresh_equals_full", "computed_interval_sound",
    "issued_decision_sound", "old_is_enrolled", "generated_is_enrolled", "received_closure_sound",
    "received_history_preserves_sources", "missing_record_blocks_closure",
    "pending_resource_blocks_closure", "unregistered_duty_rejected", "observed_interval",
    "observed_received_end_to_end", "Fixture.ai_realized", "Fixture.models_inhabited",
    "Fixture.positive_local_certificates", "Fixture.withdrawal_keeps_unrelated_certificates",
    "Fixture.withdrawal_has_real_counterexample", "Fixture.shared_withdrawal_rechecks_all",
    "Fixture.local_rule_change_is_local", "Fixture.unrelated_record_preserves_existing_proofs",
    "Fixture.positive_receipt", "Fixture.withdrawn_receipt_enrolls_duty",
    "Fixture.missing_each_record_rejected", "Fixture.rejection_examples", "Fixture.both_sources_survive",
    "Fixture.changed_model_redecision", "Fixture.changed_model_receipt",
    "Compressed.lower_index", "Compressed.upper_index", "Compressed.compression_preserves_all_withdrawals",
    "Compressed.compressed_matches_endpoint_envelope", "Compressed.forView_eq", "Compressed.forView_sound",
    "Compressed.sourceView_same_records", "Compressed.certifiedForView_eq",
    "Compressed.compressed_local_equals_full", "Compressed.compressed_packet_equals_full",
    "Compressed.compressed_receipt_equals_full",
)
AUDIT_DECLARATIONS = tuple("ResponsibilityOS.AssuranceEvolution." + name for name in _CORE_AUDIT) + \
    tuple("ResponsibilityOS.AssuranceEvolution.BeaconCase." + name for name in _BEACON_AUDIT) + \
    tuple("ResponsibilityOS.AssuranceEvolution.Integration." + name for name in _INTEGRATION_AUDIT)
ALLOWED_AXIOMS = frozenset(("propext", "Classical.choice", "Quot.sound"))


def lean_without_comments(source):
    """Remove nested block comments, line comments, and string contents."""
    out, i, depth, quoted = [], 0, 0, False
    while i < len(source):
        pair = source[i:i + 2]
        if depth:
            if pair == "/-":
                depth += 1
                i += 2
            elif pair == "-/":
                depth -= 1
                i += 2
            else:
                out.append("\n" if source[i] == "\n" else " ")
                i += 1
        elif quoted:
            if source[i] == "\\":
                i += 2
            elif source[i] == '"':
                quoted = False
                i += 1
            else:
                out.append("\n" if source[i] == "\n" else " ")
                i += 1
        elif pair == "/-":
            depth = 1
            i += 2
        elif pair == "--":
            end = source.find("\n", i)
            i = len(source) if end < 0 else end
        elif source[i] == '"':
            quoted = True
            i += 1
        else:
            out.append(source[i])
            i += 1
    require(depth == 0 and not quoted, "unterminated Lean comment or string")
    return "".join(out)


def audit_lean():
    root = Path(__file__).resolve().parent
    source = root / "ResponsibilityOS" / "AssuranceEvolution.lean"
    require(source.is_file(), "missing AssuranceEvolution.lean")
    clean = lean_without_comments(source.read_text(encoding="utf-8"))
    forbidden = re.findall(r"\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe)\b", clean)
    require(not forbidden, "forbidden Lean construct: " + repr(sorted(set(forbidden))))
    require(AUDIT_DECLARATIONS and len(set(AUDIT_DECLARATIONS)) == len(AUDIT_DECLARATIONS),
            "empty or duplicate Lean audit declaration list")
    require(all(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9'.]*", name) for name in AUDIT_DECLARATIONS),
            "invalid audit declaration name")
    version = subprocess.run(["lake", "env", "lean", "--version"], cwd=root, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    require(version.returncode == 0 and "version 4.19.0" in version.stdout, "Lean 4.19.0 required")
    body = "import ResponsibilityOS.AssuranceEvolution\n" + "\n".join(
        "#print axioms " + name for name in AUDIT_DECLARATIONS) + "\n"
    with tempfile.TemporaryDirectory(prefix="responsibility-axioms-") as temporary:
        audit_input = Path(temporary) / "Audit.lean"
        audit_input.write_text(body, encoding="utf-8")
        process = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(audit_input)],
                                 cwd=root, text=True, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, check=False)
    require(process.returncode == 0, "Lean axiom audit compilation failed:\n" + process.stdout)
    checked, dependencies = check_axiom_output(process.stdout, AUDIT_DECLARATIONS)
    return {"declarations_checked": len(checked), "names": checked,
            "transitive_axioms": sorted(dependencies), "new_source_forbidden_construct_scan": "passed"}


def check_axiom_output(output, names):
    """Fail closed on absent, ambiguous, or unauthorized dependency reports."""
    require(names and len(set(names)) == len(names), "empty or duplicate axiom report names")
    checked, dependencies = [], set()
    for name in names:
        marker = r"['`]?" + re.escape(name) + r"['`]?"
        none = re.search(marker + r" does not depend on any axioms", output)
        found = re.search(marker + r" depends on axioms:\s*\[([^\]]*)\]", output, re.DOTALL)
        require(bool(none) != bool(found), "missing or ambiguous axiom result for " + name + ":\n" + output)
        axioms = set() if none else {a.strip() for a in found.group(1).split(",") if a.strip()}
        require(axioms <= ALLOWED_AXIOMS, "unapproved axioms for " + name + ": " + repr(axioms))
        checked.append(name)
        dependencies.update(axioms)
    return checked, dependencies


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit-lean", action="store_true", help="audit the declared Lean proof dependencies")
    args = parser.parse_args()
    if args.audit_lean:
        results = {"lean_axiom_audit": audit_lean()}
    else:
        observations, results = fixtures_01_02()
        for part in (fixtures_03_04(observations), fixture_05(), fixture_06(), fixture_07(),
                     fixture_08(), fixture_09(), fixture_10(observations)):
            require(not set(results) & set(part), "duplicate fixture identifier")
            results.update(part)
        require(set(results) == {"F%02d" % n for n in range(1, 11)}, "missing required fixture")
        results["scope"] = (
            "Exact finite synthetic regressions; agreement with same-information graph and relational baselines. "
            "No claim of optimal physical-model inference, arbitrary future-query sufficiency, "
            "human usability measurement, deployment validation, or total economic superiority."
        )
    print(json.dumps(results, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
