#!/usr/bin/env python3
"""Beacon の共通行予算から三種類の保証、失効、承継を厳密有理数で検算。

実行: python3 verify_cross_assurance.py （Python 3.9 以上、標準ライブラリのみ）。
書込み・通信・乱数による合否判定はない。全検査は -O でも有効。

数値モデルは二状態・二時刻。安全性は状態、AI と cyber は同じ行列・初期値・
環境を共有し指定操作だけが異なる二軌道の性質である。有限の 3^4 行列標本は
区間全体の証明の代用ではない。区間全体についての上界は Lean の Beacon
定理と同じ行予算から別に計算する。標本は反例と実装の検算に用いる。

Registry は受領者が真正性・対象対応を確認した外部入力という信頼境界。
このプログラムは署名検証・実機のモデル適合・法的権限を生成しない。
「hold」は保証の不足、「noCase」は宣言した事例集合の空性。可能事例の反例は
実際の事故の認定ではない。数値証拠と承認・実行・効果の証拠を区別する。
"""

from dataclasses import dataclass, replace
from fractions import Fraction as F
from itertools import product
import json
import sys

_bytecode_setting = sys.dont_write_bytecode
try:
    sys.dont_write_bytecode = True
    from verify_beacon_evidence import (
        KERNEL_BOXES, KERNEL_TABLE, SCALE, apply_matrix, band_budget,
        compatible, error_bound, four_entries, local_coefficients, local_enclosure,
        middle, sample_matrix, solve_linear,
    )
    from verify_responsibility_handoff import (
        Boundary, Duty, End, Epoch, Facts, Handoff, Row, advance,
        certificate_verdict, local_table, max_plus,
    )
finally:
    sys.dont_write_bytecode = _bytecode_setting


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


DOMAINS = ("safety", "ai", "cyber")
NON_APPLICABLE, HOLD, NO_CASE = "nonApplicable", "hold", "noCase"
UNIVERSE = tuple(product((0, 1), repeat=3))  # (a, c1, c2), jointly specified
EXCLUSIVE = tuple(p for p in UNIVERSE if p[1] + p[2] <= 1)
D = KERNEL_TABLE[0][0] + KERNEL_TABLE[0][1]
# The doubled-grid diagonal width and both certified infinite tails.
C = KERNEL_TABLE[0][1] - KERNEL_TABLE[0][0] + 2 * (SCALE // 256)
RHO = F(C, D)


def norm(vector):
    return max(map(abs, vector), default=F(0))


def difference(left, right):
    return tuple(a - b for a, b in zip(left, right))


def operator(matrix):
    return tuple(tuple(F(int(i == j)) - F(matrix[i][j], D)
                       for j in range(2)) for i in range(2))


def matrix_samples():
    diagonal, off = KERNEL_TABLE[:2]
    values = lambda p: (2 * p[0], p[0] + p[1], 2 * p[1])
    return tuple(((a, b), (c, d))
                 for a, b, c, d in product(values(diagonal), values(off),
                                           values(off), values(diagonal)))


def physical_input(bits, intervention):
    a, c1, c2 = bits
    return (F(3 + (0 if intervention in ("noCyber", "baseline") else c1 + c2)),
            F(3 + (0 if intervention in ("noAI", "baseline") else a)))


def trajectory(a, inputs, initial=(F(0), F(0))):
    states = [tuple(initial)]
    for forcing in inputs:
        states.append(tuple(x + u for x, u in zip(apply_matrix(a, states[-1]), forcing)))
    return tuple(states)


def error_path(rho, initial, forcings, model_errors=None, reference_bounds=None):
    """E[t+1] = rho*E[t] + delta[t]*X[t] + zeta[t], including t=0."""
    require(rho >= 0 and initial >= 0 and all(x >= 0 for x in forcings), "negative budget")
    if model_errors is None:
        model_errors = (F(0),) * len(forcings)
        reference_bounds = (F(0),) * len(forcings)
    require(len(forcings) == len(model_errors) == len(reference_bounds), "budget length")
    require(all(x >= 0 for x in model_errors + reference_bounds), "negative mismatch bound")
    path = [F(initial)]
    for zeta, delta, bound in zip(forcings, model_errors, reference_bounds):
        path.append(rho * path[-1] + delta * bound + zeta)
    return tuple(path)


@dataclass(frozen=True)
class Context:
    subject: str = "Beacon/two-state-system"
    action: str = "run-with-ai-and-cyber-inputs"
    model: str = "beacon-128-interval-v1/two-state"
    calibration: str = "calibration/1"
    rules: str = "bounded-state-and-paired-influence/1"
    owner: str = "receiving-assurance-team"
    generation: int = 0
    horizon: int = 2
    limits: tuple = (F(7), F(5, 4), F(3, 2))
    reference_radius: F = F(4)


@dataclass(frozen=True)
class Record:
    identifier: str
    role: str
    context: Context
    valid_through: int
    body: tuple


@dataclass(frozen=True)
class Claim:
    domain: str
    status: str
    bounds: tuple
    dependencies: tuple  # full records, not just submitted IDs
    observation_support: tuple
    admissible_inputs: tuple
    reason: str
    initial_witness: tuple = ()  # midpoint matrix is fixed by the model record


@dataclass(frozen=True)
class Envelope:
    context: Context
    registry: tuple
    claims: tuple


def registry_for(context, coupling=True, alternative=False):
    def record(role, body, identifier=None):
        return Record(identifier or role + "/g" + str(context.generation), role,
                      context, context.generation, tuple(body))
    records = [record("model", (KERNEL_TABLE, "x'=Ax+u")),
               record("prior", (F(8),)),
               record("observation/0", (F(0), F(0))),
               record("observation/1", (F(0), F(0)))]
    if coupling:
        records.append(record("joint-input", EXCLUSIVE,
                              "independent-exclusivity" if alternative else "exclusivity"))
    for role in ("attribution", "authority", "approval", "authenticity", "execution", "effect"):
        records.append(record(role, (True,)))
    return tuple(records)


def current(record, context):
    return (record.context == context and type(context.generation) is int and
            context.generation <= record.valid_through)


def relevant(domain, context, registry):
    roles = {"model"}
    if domain == "safety":
        roles.update(("prior", "observation/0", "observation/1"))
    if domain == "cyber":
        roles.add("joint-input")
    # Expired constraints are removed from the world restrictions, not silently
    # kept as numerically useful evidence. Their disappearance changes this key.
    return tuple(sorted((r for r in registry if r.role in roles and current(r, context)),
                        key=lambda r: r.identifier))


def exact_number(value):
    return type(value) is int or isinstance(value, F)


def well_formed_context(context):
    return (isinstance(context, Context) and
            all(isinstance(v, str) and v for v in
                (context.subject, context.action, context.model, context.calibration,
                 context.rules, context.owner)) and
            type(context.generation) is int and context.generation >= 0 and
            type(context.horizon) is int and context.horizon >= 0 and
            isinstance(context.limits, tuple) and len(context.limits) == 3 and
            all(exact_number(v) for v in context.limits) and
            exact_number(context.reference_radius) and context.reference_radius >= 0)


def well_formed_registry(registry):
    return (isinstance(registry, (tuple, list)) and
            all(isinstance(r, Record) and isinstance(r.identifier, str) and r.identifier and
                isinstance(r.role, str) and well_formed_context(r.context) and
                type(r.valid_through) is int and isinstance(r.body, tuple) for r in registry) and
            len({r.identifier for r in registry}) == len(registry))


def evaluate_claim(domain, context, registry):
    deps = (relevant(domain, context, registry)
            if well_formed_context(context) and well_formed_registry(registry) else ())
    def unknown(reason):
        return Claim(domain, HOLD, (), deps, (), (), reason)
    if not well_formed_context(context):
        return unknown("invalid context schema")
    if not well_formed_registry(registry):
        return unknown("invalid registry or duplicate identity")
    if context.model != Context().model:
        return unknown("unsupported or invalid numerical model")
    models = [r for r in deps if r.role == "model"]
    if len(models) != 1 or models[0].body != (KERNEL_TABLE, "x'=Ax+u"):
        return unknown("missing or unsupported model evidence")
    allowed = UNIVERSE
    if domain == "cyber":
        for record in deps:
            if record.role == "joint-input":
                if any(bits not in UNIVERSE for bits in record.body):
                    return unknown("joint input constraint outside declared universe")
                allowed = tuple(bits for bits in allowed if bits in record.body)
        if not allowed and context.horizon > 0:
            return Claim(domain, NO_CASE, (), deps, (), (), "empty joint input set")
    support, initial_witness = (), ()
    if domain == "safety":
        rows = {role: [r for r in deps if r.role == role]
                for role in ("prior", "observation/0", "observation/1")}
        if any(len(rs) != 1 for rs in rows.values()):
            return unknown("missing independent prior or used observation")
        prior_record = rows["prior"][0]
        if (len(prior_record.body) != 1 or not exact_number(prior_record.body[0]) or
                prior_record.body[0] < 0):
            return unknown("invalid independent prior")
        prior = prior_record.body[0]
        reports, radii = {}, {}
        for i in range(2):
            body = rows["observation/" + str(i)][0].body
            if len(body) != 2 or not all(exact_number(v) for v in body) or body[1] < 0:
                return unknown("invalid observation")
            reports[i], radii[i] = body
        # A bound on every compatible state alone can be vacuous. Certify an
        # actual model/initial-state realization before issuing an omission.
        for i in range(2):
            row_budget = prior * sum((KERNEL_BOXES[abs(i - j)][1] for j in range(2)), F(0))
            if abs(reports[i]) > row_budget + radii[i]:
                return Claim(domain, NO_CASE, (), deps, (0, 1), UNIVERSE,
                             "prior and observation imply a contradictory row bound")
        midpoint = sample_matrix(KERNEL_BOXES, 2, lambda box, _i, _j: middle(box))
        initial_witness = tuple(solve_linear(midpoint, [reports[i] for i in range(2)]))
        if not compatible(KERNEL_BOXES, midpoint, initial_witness, reports, F(0), prior):
            # Searching one fixed matrix is deliberately incomplete. Failure
            # cannot prove absence of compatible cases at other matrices.
            return unknown("nonempty initial realization not established")
        initial_bounds, used = [], set()
        for i in range(2):
            coeff, residual = local_coefficients(2, i, 0, 1, KERNEL_BOXES)
            lo, hi, _ = local_enclosure(coeff, residual, reports, radii, prior,
                                        band_budget(KERNEL_BOXES, 0))
            used.update(coeff)
            initial_bounds.append(max(abs(lo), abs(hi)))
        support = tuple(sorted(used))
        # This enclosing design estimate is the n=1 Beacon theorem. The actual
        # computed residual is tighter; both are checked below in the example.
        eta = max(radii.values())
        design = max(abs(v) for v in reports.values()) / middle(KERNEL_BOXES[0])
        design += error_bound(RHO, prior,
                              (band_budget(KERNEL_BOXES, 0) * prior + eta) /
                              middle(KERNEL_BOXES[0]), 1)
        require(max(initial_bounds) <= design, "residual exceeds Beacon design bound")
        radius = context.reference_radius
        if design > radius or RHO * radius + 3 > radius:
            return unknown("reference invariant not established")
        # The state proof intentionally supports every simultaneous (c1,c2),
        # so withdrawing the coupling evidence does not invalidate it.
        forcing = max(norm(physical_input(p, "actual")[i] - F(3)
                           for i in range(2)) for p in UNIVERSE)
        errors = error_path(RHO, F(0), (forcing,) * context.horizon)
        bounds = tuple(radius + e for e in errors)
    else:
        forcing = max((F(p[0] if domain == "ai" else p[1] + p[2])
                       for p in allowed), default=F(0))
        bounds = error_path(RHO, F(0), (forcing,) * context.horizon)
    status = (NON_APPLICABLE if max(bounds) <= context.limits[DOMAINS.index(domain)]
              else HOLD)
    return Claim(domain, status, bounds, deps, support, tuple(allowed),
                 "proved upper bound" if status == NON_APPLICABLE else
                 "upper bound insufficient; no incident inferred", initial_witness)


def issue(context, registry):
    snapshot = (tuple(sorted(registry, key=lambda r: r.identifier))
                if well_formed_registry(registry) else tuple(registry))
    return Envelope(context, snapshot,
                    tuple(evaluate_claim(d, context, snapshot) for d in DOMAINS))


def verify(received, expected_context, verified_registry):
    """Wire certificate acceptance reproduces every field from receiver inputs."""
    if (not isinstance(received, Envelope) or not well_formed_context(received.context) or
            not well_formed_registry(received.registry) or not isinstance(received.claims, tuple) or
            len(received.claims) != 3 or not all(isinstance(c, Claim) for c in received.claims) or
            not well_formed_context(expected_context) or not well_formed_registry(verified_registry)):
        return False
    # Do not catch arithmetic/assertion failures here: those are implementation
    # regressions, not malformed wire data, and must fail the verification job.
    return received == issue(expected_context, verified_registry)


def incremental(previous, context, registry):
    """Reuse an internally verified local result only with its entire input slice.

    External envelopes first pass the ordinary verifier. A refreshed envelope
    always binds the complete current registry, even if all local claims reuse.
    The checks deliberately recompute both old and new full evaluations as
    test oracles. Reuse labels therefore describe mathematical eligibility,
    not a measured reduction in runtime or cost. This is equivalence for this
    evaluator, not completeness among all possible proof methods.
    """
    require(verify(previous, previous.context, previous.registry), "unverified cache")
    snapshot = (tuple(sorted(registry, key=lambda r: r.identifier))
                if well_formed_registry(registry) else tuple(registry))
    claims, reused = [], []
    for old in previous.claims:
        if (well_formed_registry(snapshot) and previous.context == context and
                old.dependencies == relevant(old.domain, context, snapshot)):
            claims.append(old)
            reused.append(old.domain)
        else:
            claims.append(evaluate_claim(old.domain, context, snapshot))
    fresh = Envelope(context, snapshot, tuple(claims))
    require(fresh == issue(context, registry), "incremental/full evaluation disagreement")
    return fresh, tuple(reused)


def generated_duties(envelope):
    context = envelope.context
    return frozenset(Duty(context.subject, context.generation, context.owner,
                          context.action + "|rule=" + claim.domain + "|rules=" +
                          context.rules + "|source-generation=" + str(context.generation) +
                          "|source=" + repr((context, claim.dependencies)))
                     for claim in envelope.claims if claim.status != NON_APPLICABLE)


def credential(role, context, registry):
    records = [r for r in registry if r.role == role and current(r, context)]
    return len(records) == 1 and records[0].body == (True,)


def stages(envelope, epoch, boundary):
    """Independent credentials gate actual adoption/execution/effect closure.

    The envelope is an internal result after verification against the receiver's
    current context/registry through accept(). Recheck its computation before
    consuming claims; this internal function alone does not establish freshness.
    """
    require(verify(envelope, envelope.context, envelope.registry), "unverified stage input")
    context, registry = envelope.context, envelope.registry
    required = generated_duties(envelope)
    enrolled = epoch.number == context.generation and required <= epoch.open_duties
    complete = all(c.status == NON_APPLICABLE for c in envelope.claims)
    upper = None if any(c.status == NO_CASE for c in envelope.claims) else F(not complete)
    facts = Facts(credential("attribution", context, registry),
                  credential("authority", context, registry) and
                  credential("approval", context, registry) and
                  credential("authenticity", context, registry),
                  credential("execution", context, registry),
                  credential("effect", context, registry),
                  bool(epoch.open_duties) or not enrolled)
    return certificate_verdict(upper, F(0), facts, boundary)


def accept(received, expected_context, verified_registry, epoch, boundary):
    """Receiver entry point: None means rejected certificate, not a claim verdict.

    Current context/registry come from the receiver, never from the packet. This
    prevents a mathematically valid historical packet from authorizing a current
    closure. The separate epoch check also prevents replay of old duty lists.
    """
    if (not verify(received, expected_context, verified_registry) or
            not isinstance(epoch, Epoch) or epoch.number != expected_context.generation):
        return None
    return stages(received, epoch, boundary)


def advance_enrolled(history, proposal, envelope, expected_context, verified_registry,
                     verified_handoffs, verified_ends):
    # The old lineage checker quantifies over declared obligations. This adapter
    # additionally enrolls every newly generated rule failure before that step.
    if (not verify(envelope, expected_context, verified_registry) or
            proposal.number != expected_context.generation or
            not generated_duties(envelope) <= proposal.open_duties):
        return None
    return advance(history, proposal, verified_handoffs, verified_ends)


def check_numeric_foundation():
    entries = four_entries()  # Independently recompute the original kernel table.
    require(entries == KERNEL_BOXES, "kernel source mismatch")
    require((D, C) == (38307648433896, 6304775962688), "integer budgets")
    for allowed in (UNIVERSE, EXCLUSIVE):
        require(all((0, c1, c2) in allowed and (a, 0, 0) in allowed
                    for a, c1, c2 in allowed), "counterfactual closure of concrete input sets")
    require(RHO == F(788096995336, 4788456054237) < F(1, 6), "strict contraction")
    delta = band_budget(entries, 0) / middle(entries[0])
    require(delta == RHO, "Beacon model residual scaling")
    design = error_bound(RHO, F(8), delta * 8, 1)
    require(design == 16 * RHO < 4 and RHO * 4 + 3 < 4, "initial/invariant bridge")
    for target in range(2):
        coeff, residual = local_coefficients(2, target, 0, 1, entries)
        lo, hi, _ = local_enclosure(coeff, residual, {0: F(0), 1: F(0)},
                                    {0: F(0), 1: F(0)}, F(8), band_budget(entries, 0))
        require(tuple(coeff) == (target,) and residual == {}, "computed support/residual")
        require(hi == -lo == 8 * RHO < design, "local and design bounds")
    return {"D": D, "C": C, "rho": str(RHO), "static_design_bound": str(design),
            "static_computed_bound": str(8 * RHO), "reference_invariant": "4"}


def check_finite_worlds():
    matrices = matrix_samples()
    live_ids, full_ids = set(), set()
    live_count = full_count = violations = 0
    maxima = {d: F(0) for d in DOMAINS}
    ctx = Context()
    live = issue(ctx, registry_for(ctx))
    withdrawn = issue(ctx, registry_for(ctx, coupling=False))
    require(tuple(c.status for c in live.claims) == (NON_APPLICABLE,) * 3, "live claims")
    require(tuple(c.status for c in withdrawn.claims) ==
            (NON_APPLICABLE, NON_APPLICABLE, HOLD), "withdrawal claims")
    for matrix_id, matrix in enumerate(matrices):
        a = operator(matrix)
        require(max(sum(map(abs, row), F(0)) for row in a) <= RHO, "sample row budget")
        for bits in product(UNIVERSE, repeat=2):
            identity = (matrix_id, bits)
            full_ids.add(identity)
            full_count += 1
            is_live = all(b in EXCLUSIVE for b in bits)
            if is_live:
                live_ids.add(identity)
                live_count += 1
            runs = {mode: trajectory(a, tuple(physical_input(b, mode) for b in bits))
                    for mode in ("actual", "noAI", "noCyber", "baseline")}
            loads = {"safety": tuple(norm(x) for x in runs["actual"]),
                     "ai": tuple(norm(difference(x, y))
                                 for x, y in zip(runs["actual"], runs["noAI"])),
                     "cyber": tuple(norm(difference(x, y))
                                    for x, y in zip(runs["actual"], runs["noCyber"]))}
            envelope = live if is_live else withdrawn
            for claim in envelope.claims:
                require(all(x <= upper for x, upper in zip(loads[claim.domain], claim.bounds)),
                        "trajectory exceeds computed upper: " + claim.domain)
                maxima[claim.domain] = max(maxima[claim.domain], max(loads[claim.domain]))
                if claim.status == NON_APPLICABLE:
                    require(max(loads[claim.domain]) <= ctx.limits[DOMAINS.index(claim.domain)],
                            "unsound omission: " + claim.domain)
            if max(loads["cyber"]) > F(3, 2):
                violations += 1
                require(not is_live, "live cyber counterexample")
            require(max(loads["safety"]) <= 7 and max(loads["ai"]) <= F(5, 4),
                    "unrestricted safety/AI bound")
    require((len(matrices), live_count, full_count, violations) == (81, 2916, 5184, 2268),
            "finite scenario counts")
    require(live_ids < full_ids and len(full_ids - live_ids) == 2268,
            "pure withdrawal must enlarge the admissible world set")
    # A realizable witness, not merely an upper bound exceeding the threshold.
    witness_bits = ((0, 0, 0), (0, 1, 1))
    for matrix in matrices:
        a = operator(matrix)
        actual = trajectory(a, tuple(physical_input(b, "actual") for b in witness_bits))
        counter = trajectory(a, tuple(physical_input(b, "noCyber") for b in witness_bits))
        require(actual[1] == counter[1] and difference(actual[2], counter[2]) == (2, 0),
                "cyber withdrawal witness must preserve prestate")
        require(norm(difference(actual[2], counter[2])) > F(3, 2), "actual witness threshold")
    # A final-state-only test misses a violation at the first transition.
    first_attack = ((0, 1, 1), (0, 0, 0))
    a = operator(matrices[len(matrices) // 2])
    attacked = trajectory(a, tuple(physical_input(b, "actual") for b in first_attack))
    removed = trajectory(a, tuple(physical_input(b, "noCyber") for b in first_attack))
    peaks = tuple(norm(difference(x, y)) for x, y in zip(attacked, removed))
    require(peaks[1] > F(3, 2) >= peaks[2], "intermediate-time violation was missed")
    safe_inputs = ((0, 0, 0),) * 2
    safe_run = trajectory(a, tuple(physical_input(b, "actual") for b in safe_inputs))
    safe_counter = trajectory(a, tuple(physical_input(b, "noCyber") for b in safe_inputs))
    require(safe_run == safe_counter, "withdrawn model must also admit a safe realization")
    return {"matrix_samples": len(matrices), "live_scenarios": live_count,
            "withdrawn_scenarios": full_count, "new_scenarios": len(full_ids - live_ids),
            "feasible_cyber_violations_after_withdrawal": violations,
            "peak_sample_loads": {d: str(v) for d, v in maxima.items()},
            "certified_bounds": {c.domain: tuple(map(str, c.bounds)) for c in live.claims},
            "withdrawn_bounds": {c.domain: tuple(map(str, c.bounds)) for c in withdrawn.claims},
            "explicit_counterexample_difference": ["2", "0"],
            "intermediate_time_violation_detected": True,
            "withdrawn_model_has_safe_and_unsafe_realizations": True,
            "incident_inferred_from_withdrawal": False}


def check_pair_recurrences():
    cases = 0
    for dimension, variant, horizon in product(range(1, 5), range(4), range(5)):
        a = tuple(tuple(F((i + j + variant) % 5 - 2, 4 * dimension)
                        for j in range(dimension)) for i in range(dimension))
        b = tuple(tuple(F((2 * i + j + variant) % 5 - 2, 5 * dimension)
                        for j in range(dimension)) for i in range(dimension))
        initial = tuple(F(i - variant, 3) for i in range(dimension))
        other = tuple(F(variant - i, 4) for i in range(dimension))
        u = tuple(tuple(F((t + 2 * i) % 7 - 3, 5) for i in range(dimension))
                  for t in range(horizon))
        v = tuple(tuple(F((2 * t + i) % 5 - 2, 7) for i in range(dimension))
                  for t in range(horizon))
        x, z = trajectory(a, u, initial), trajectory(b, v, other)
        rho = max(sum(map(abs, row), F(0)) for row in a)
        rho_b = max(sum(map(abs, row), F(0)) for row in b)
        delta = max(sum((abs(p - q) for p, q in zip(ar, br)), F(0))
                    for ar, br in zip(a, b))
        # Reference state bounds are propagated from primitive initial/input data.
        state_bounds = error_path(rho_b, norm(other), tuple(norm(w) for w in v))
        error = error_path(rho, norm(difference(initial, other)),
                           tuple(norm(difference(p, q)) for p, q in zip(u, v)),
                           (delta,) * horizon, state_bounds[:-1])
        require(all(norm(state) <= bound for state, bound in zip(z, state_bounds)),
                "reference invariant propagation")
        require(all(norm(difference(p, q)) <= bound for p, q, bound in zip(x, z, error)),
                "time-varying input paired recurrence")
        # The same-model special case uses the same inputs and arbitrary starts.
        same = trajectory(a, v, other)
        same_error = error_path(rho, norm(difference(initial, other)),
                               tuple(norm(difference(p, q)) for p, q in zip(u, v)))
        require(all(norm(difference(p, q)) <= bound
                    for p, q, bound in zip(x, same, same_error)), "same-model recurrence")
        cases += 1
    require(cases == 80, "paired recurrence case count")
    require(error_path(F(1, 3), F(2), ()) == (F(2),), "nonzero initial/horizon zero")
    # Omitting a model mismatch term would give zero despite a difference of one.
    x = trajectory(((F(0),),), ((F(0),),), (F(2),))
    z = trajectory(((F(1, 2),),), ((F(0),),), (F(2),))
    require(norm(difference(x[1], z[1])) == 1 > 0, "model-mismatch counterexample")
    return {"arbitrary_start_and_horizon_cases": cases,
            "dimensions_tested": [1, 2, 3, 4], "horizons_tested": [0, 1, 2, 3, 4]}


def check_binding_and_cache():
    ctx, registry = Context(), registry_for(Context())
    initial = issue(ctx, registry)
    require(verify(initial, ctx, registry), "fresh certificate")
    malformed = ((None, ctx, registry), (replace(initial, claims=None), ctx, registry),
                 (replace(initial, registry=None), ctx, registry), (initial, ctx, None),
                 (initial, replace(ctx, horizon="two"), registry))
    require(all(not verify(packet, expected, records) for packet, expected, records in malformed),
            "malformed packet or receiver input raised/accepted")
    rejects = 0
    altered_contexts = [replace(ctx, subject="different-system"), replace(ctx, action="different-action"),
                        replace(ctx, model="different-model"), replace(ctx, calibration="calibration/2"),
                        replace(ctx, rules="different-rules"), replace(ctx, owner="different-owner"),
                        replace(ctx, generation=1), replace(ctx, horizon=1),
                        replace(ctx, limits=(F(6), F(5, 4), F(3, 2))),
                        replace(ctx, reference_radius=F(3))]
    for altered in altered_contexts:
        require(not verify(initial, altered, registry), "context replay accepted")
        rejects += 1
    fake_claims = [replace(initial.claims[0], bounds=(F(0),) * 3),
                   replace(initial.claims[0], dependencies=initial.claims[0].dependencies[1:]),
                   replace(initial.claims[0], observation_support=()),
                   replace(initial.claims[0], status=HOLD),
                   replace(initial.claims[0], admissible_inputs=EXCLUSIVE),
                   replace(initial.claims[0], initial_witness=(F(1), F(1)))]
    for fake in fake_claims:
        require(not verify(replace(initial, claims=(fake,) + initial.claims[1:]), ctx, registry),
                "receiver trusted submitted certificate field")
        rejects += 1
    model = next(r for r in registry if r.role == "model")
    altered_body = tuple(replace(r, body=(KERNEL_TABLE, "changed-dynamics")) if r == model else r
                         for r in registry)
    require(not verify(initial, ctx, altered_body), "same ID changed content replay")
    require(all(c.status == HOLD for c in issue(ctx, altered_body).claims), "unknown model certified")
    rejects += 1
    changed_id = tuple(replace(r, identifier="new-model-source") if r == model else r for r in registry)
    require(not verify(initial, ctx, changed_id), "different ID same content replay")
    rejects += 1
    duplicated = registry + (model,)
    require(all(c.status == HOLD for c in issue(ctx, duplicated).claims), "ambiguous identity certified")
    inexact = tuple(replace(r, body=(0.1, F(0))) if r.role == "observation/0" else r for r in registry)
    require(issue(ctx, inexact).claims[0].status == HOLD, "inexact numeric evidence accepted")
    missing = tuple(r for r in registry if r.role != "observation/1")
    require(issue(ctx, missing).claims[0].status == HOLD, "missing observation treated as evidence")
    withdrawn = tuple(r for r in registry if r.role != "joint-input")
    new, reused = incremental(initial, ctx, withdrawn)
    require(reused == ("safety", "ai") and new.claims[2].status == HOLD, "selective withdrawal")
    require(not verify(initial, ctx, withdrawn), "expired envelope reused")
    expired = tuple(replace(r, valid_through=-1) if r.role == "joint-input" else r for r in registry)
    expired_cert, expiry_reuse = incremental(initial, ctx, expired)
    require(expiry_reuse == reused and expired_cert.claims == new.claims, "expiry versus removal")
    alternative = registry_for(ctx, alternative=True)
    restored, alternate_reuse = incremental(new, ctx, alternative)
    require(alternate_reuse == ("safety", "ai") and
            all(c.status == NON_APPLICABLE for c in restored.claims), "independent replacement proof")
    require(not verify(initial, ctx, alternative) and verify(restored, ctx, alternative),
            "replacement proof must produce a fresh envelope")
    unrelated = registry + (Record("unrelated-note", "note", ctx, 0, ("archived",)),)
    _, unrelated_reuse = incremental(initial, ctx, unrelated)
    require(unrelated_reuse == DOMAINS and not verify(initial, ctx, unrelated), "full envelope refresh")
    _, unchanged_reuse = incremental(initial, ctx, registry)
    require(unchanged_reuse == DOMAINS, "unchanged local cache")
    _, content_reuse = incremental(initial, ctx, altered_body)
    require(content_reuse == (), "changed primitive content cached")
    # All current-generation records are revalidated when the context changes.
    next_ctx = replace(ctx, generation=1)
    next_registry = registry_for(next_ctx)
    _, epoch_reuse = incremental(initial, next_ctx, next_registry)
    require(epoch_reuse == (), "generation binding omitted")
    empty = tuple(replace(r, body=()) if r.role == "joint-input" else r for r in registry)
    require(issue(ctx, empty).claims[2].status == NO_CASE, "empty set mistaken for universal evidence")
    impossible = tuple(replace(r, body=(F(0),)) if r.role == "prior" else
                       replace(r, body=(F(1, 10), F(0))) if r.role == "observation/0"
                       else r for r in registry)
    require(issue(ctx, impossible).claims[0].status == NO_CASE,
            "inconsistent observation accepted through vacuous state bound")
    # A non-midpoint realization exists, although this simple witness search
    # misses it. That must remain hold, never noCase or certified.
    alternative_matrix = sample_matrix(KERNEL_BOXES, 2,
                                      lambda box, i, j: box[1] if i == j else middle(box))
    alternative_state = (F(1, 2), F(0))
    alternative_reports = apply_matrix(alternative_matrix, alternative_state)
    incomplete = tuple(replace(r, body=(F(1, 2),)) if r.role == "prior" else
                       replace(r, body=(alternative_reports[0], F(0))) if r.role == "observation/0" else
                       replace(r, body=(alternative_reports[1], F(0))) if r.role == "observation/1"
                       else r for r in registry)
    require(compatible(KERNEL_BOXES, alternative_matrix, alternative_state,
                       dict(enumerate(alternative_reports)), F(0), F(1, 2)), "alternate realization")
    require(issue(ctx, incomplete).claims[0].status == HOLD, "failed witness search misclassified")
    zero_ctx = replace(ctx, horizon=0)
    zero_registry = tuple(replace(r, body=()) if r.role == "joint-input" else r
                          for r in registry_for(zero_ctx))
    require(issue(zero_ctx, zero_registry).claims[2].status == NON_APPLICABLE,
            "zero-horizon empty input word must exist")
    return {"tampered_certificates_and_contexts_rejected": rejects,
            "reuse_after_joint_withdrawal": reused, "reuse_after_unrelated_change": unrelated_reuse,
            "reuse_after_generation_change": epoch_reuse,
            "alternative_proof_reissues_envelope": True, "no_case_distinct_from_hold": True,
            "inconsistent_observation_rejected": True, "incomplete_witness_search_holds": True,
            "malformed_packets_and_inputs_rejected": len(malformed)}


def check_independent_policy_and_lineage():
    ctx = Context()
    registry = registry_for(ctx)
    live = issue(ctx, registry)
    empty_epoch = Epoch(0, frozenset())
    ready = Boundary(True, True, True, "PASS")
    require(accept(live, ctx, registry, empty_epoch, ready) == (True, True, True), "baseline closure")
    blocked = 0
    for role in ("attribution", "authority", "approval", "authenticity", "execution", "effect"):
        for mutation in ("absent", "false", "wrong-scope"):
            changed = tuple(r for r in registry if mutation != "absent" or r.role != role)
            changed = tuple(replace(r, body=(False,)) if r.role == role and mutation == "false"
                            else replace(r, context=replace(ctx, subject="other"))
                            if r.role == role and mutation == "wrong-scope" else r for r in changed)
            envelope = issue(ctx, changed)
            require(all(c.status == NON_APPLICABLE for c in envelope.claims),
                    "policy credential changed numerical truth")
            expected = ((False, False, False) if role == "attribution" else
                        (True, False, False) if role in ("authority", "approval", "authenticity") else
                        (True, True, False))
            require(accept(envelope, ctx, changed, empty_epoch, ready) == expected,
                    "incorrect stage gates for " + role + "/" + mutation)
            blocked += 1
    for resource in ("PENDING", "FAIL"):
        require(accept(live, ctx, registry, empty_epoch,
                       replace(ready, resource_check=resource))[2] is False,
                "recheck bypassed")
    # A prior authorized endpoint stays recorded. Expiry creates a fresh duty;
    # it does not rewrite the old action's authority or claim a past incident.
    original = Duty(ctx.subject, 0, "original-owner", "historical-effect-confirmation")
    start = (Epoch(0, frozenset((original,))),)
    next_ctx = replace(ctx, generation=1)
    expired_registry = registry_for(next_ctx, coupling=False)
    expired = issue(next_ctx, expired_registry)
    next_registry = registry_for(next_ctx)
    require(accept(live, next_ctx, next_registry, Epoch(1, frozenset()), ready) is None,
            "historical certificate authorized current finalization")
    require(accept(issue(next_ctx, next_registry), next_ctx, next_registry,
                   Epoch(1, frozenset()), ready) == (True, True, True), "fresh finalization")
    same_epoch_withdrawn = registry_for(ctx, coupling=False)
    require(accept(live, ctx, same_epoch_withdrawn, empty_epoch, ready) is None,
            "old evidence snapshot authorized same-generation finalization")
    require(accept(live, ctx, registry, Epoch(1, frozenset()), ready) is None,
            "old duty epoch replayed during finalization")
    generated = generated_duties(expired)
    require(len(generated) == 1 and "rule=cyber" in next(iter(generated)).task, "generated review duty")
    alternate_source = expired_registry + (
        Record("all-inputs-explicit", "joint-input", next_ctx, 1, UNIVERSE),)
    alternate_failure = issue(next_ctx, alternate_source)
    require(alternate_failure.claims[2].status == HOLD and
            generated_duties(alternate_failure) != generated,
            "review duties lost the relevant failure evidence snapshot")
    ending = End(original, "verified-effect-and-authorized-close")
    closes = {ending.token: (original, 1)}
    enrolled = Epoch(1, generated, (), (ending,))
    middle = advance_enrolled(start, enrolled, expired, next_ctx, expired_registry, {}, closes)
    require(middle == (start[0], enrolled), "new obligation not enrolled")
    tampered = replace(expired, claims=expired.claims[:2] +
                       (replace(expired.claims[2], status=NON_APPLICABLE),))
    require(advance_enrolled(start, enrolled, tampered, next_ctx, expired_registry, {}, closes) is None,
            "forged status removed generated obligation")
    missing = replace(enrolled, open_duties=frozenset())
    require(advance(start, missing, {}, closes) is not None and
            advance_enrolled(start, missing, expired, next_ctx, expired_registry, {}, closes) is None,
            "lineage adapter must enforce newly computed obligation coverage")
    require(accept(expired, next_ctx, expired_registry, enrolled, ready)[2] is False and
            accept(expired, next_ctx, expired_registry, missing, ready)[2] is False,
            "missing duty made closure possible")
    require(advance_enrolled(start, enrolled, live, next_ctx, expired_registry, {}, closes) is None,
            "historical certificate bypassed current generated duty enrollment")
    source = next(iter(generated))
    target = replace(source, generation=2, owner="next-company")
    transfer = Handoff(source, frozenset((target,)), "verified-receiver-transfer")
    routes = {transfer.token: (source, transfer.targets)}
    second = Epoch(2, frozenset((target,)), (transfer,))
    continued = advance(middle, second, routes, closes)
    require(continued == middle + (second,), "generated obligation not carried forward")
    require(advance(middle, replace(second, open_duties=frozenset()), routes, closes) is None and
            advance(middle, replace(second, handoffs=()), routes, closes) is None,
            "lost obligation accepted by existing lineage checker")
    final_end = End(target, "verified-new-investigation-complete")
    final = Epoch(3, frozenset(), (), (final_end,))
    final_closes = {**closes, final_end.token: (target, 3)}
    complete = advance(continued, final, routes, final_closes)
    require(complete == continued + (final,), "authorized review completion")
    require(complete[1].ends == (ending,) and complete[1].open_duties == generated,
            "past record altered after transfer or closure")
    require(blocked == 18, "independent credential regression count")
    return {"independent_credential_failures_blocked": blocked,
            "resource_recheck_failures_blocked": 2, "generated_cyber_duties": len(generated),
            "history_epochs_checked": len(complete), "unenrolled_duty_rejected": True,
            "historical_endpoint_preserved": True, "failure_source_bound_to_duty": True,
            "finalization_replays_rejected": 3, "lineage_replay_rejected": True}


def check_correlated_handoff():
    result = {}
    for name, joint in (("live", EXCLUSIVE), ("withdrawn", UNIVERSE)):
        true_max = max(p[1] + p[2] for p in joint)
        marginal_max = max(p[1] for p in joint) + max(p[2] for p in joint)
        require(true_max <= marginal_max, "marginal conservative bound")
        # Refine the key to a complete joint input. Each bucket is a full
        # singleton Cartesian product, exactly satisfying the old theorem.
        left = tuple(Row(k, p[1]) for k, p in enumerate(joint))
        right = tuple(Row(k, p[2]) for k, p in enumerate(joint))
        keyed = max_plus(local_table(left), local_table(right), False, tuple(range(len(joint))))
        require(keyed == true_max, "key-refined handoff not exact")
        result[name] = {"true_joint_max": true_max, "independent_marginal_upper": marginal_max,
                        "refined_key_max": keyed}
    require(result["live"]["true_joint_max"] == 1 < result["live"]["independent_marginal_upper"] == 2,
            "missing correlation counterexample")
    require(result["withdrawn"]["true_joint_max"] == 2,
            "two omitted channels must not each reuse a budget of one")
    return result


def main():
    results = {
        "numeric_foundation": check_numeric_foundation(),
        "finite_worlds": check_finite_worlds(),
        "paired_recurrences": check_pair_recurrences(),
        "binding_and_cache": check_binding_and_cache(),
        "policy_and_lineage": check_independent_policy_and_lineage(),
        "correlated_handoff": check_correlated_handoff(),
        "scope": "Exact finite checks and independently recomputed bounds; no economic superiority claim.",
    }
    print(json.dumps(results, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
