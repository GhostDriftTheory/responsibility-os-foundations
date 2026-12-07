# Responsibility OS — Mathematical Foundations

[![Verify Lean and Python](https://github.com/GhostDriftTheory/responsibility-os-foundations/actions/workflows/verify.yml/badge.svg)](https://github.com/GhostDriftTheory/responsibility-os-foundations/actions)

Beacon, finite closure, and the preservation of assurance semantics — with reproducible checks and machine-checked proofs.

This repository is a technical research report by AI Assurance, Inc., together with reproducible Python checks and a Lean 4 development. It is published to be inspected and, above all, **to be attacked** by external reviewers. It is a self-evaluation by the authors, not an independent peer review.

## The question

A finite measurement can prove that an operation meets a numeric criterion. A real decision needs more than that number: *who* was authorized to adopt the operation, whether that authority still held at execution, whether the intended effect actually occurred, and whether the result may still be relied on after the evidence that justified it has expired.

So the question this work takes seriously is:

> **Given only finite observation and finite computation, how far can we settle assurance *and* the responsibility that rides on it — and exactly what must be preserved to carry a verdict from one stage, boundary, or organization to the next?**

The interesting part is not that a finite certificate exists, but *how you generate the finite evidence a given assurance goal actually needs*, and *what you are allowed to decide with it afterwards*.

This also concerns **legitimate freedom of action**: a system should retain the choices justified by its evidence, distinguish a proved violation of a declared criterion from an unresolved case, and keep the human decision maker's underlying purpose separate from the changing model and rule. An unresolved case calls for the specified review; a numerical pass alone does not grant execution authority.

## The answer this work constructs

Beacon × finite closure answers the question as a single chain. This repository builds a concrete finite model of that chain and verifies it two ways — reproducible rational-arithmetic checks (Python) and machine-checked theorems (Lean 4). The chain:

1. **Bound the residual analytically *and* dynamically, from the same mathematical structure.** The same Beacon observation matrix yields a rational margin that both (a) bounds the identification error of a static estimate and (b) bounds the finite-horizon trajectory error of an explicitly constructed discrete-time system driven by that matrix. One Beacon matrix produces both guarantees, not two unrelated arguments. (The dynamic side is a discrete-time construction; the continuous-time dissipation argument stays in the report's prose and is not part of the Lean.)
   → `beacon_static`, `beacon_dynamic` (`ObservationClosure`), on `trajectory_error_bound`, `state_invariant`, `one_sided_tail` (`ObservationClosure`), `uniform_row_margin` (`BeaconEvidence`), `uniform_pulse_energy` (`RowMargin`).

2. **Derive which observations are *needed* — and prove the count is minimal.** From the target question, derive the required observations, bound how many distinct rows a window actually acquires, and, in the limited model, prove that **two observations are decisive and that no single observation is**.
   → `minimum_two` (`EvidenceToHandoff`), `observation_count`, `input_cone_suffices`, `cone_count_formula` (`ObservationClosure`), `exactDecoder_iff` (`EvidenceDecoding`).

3. **Turn the bound into a rule verdict, keeping the non-applicability witness.** The rational interval decides a threshold rule (applies / does not apply / hold) and keeps the explicit witness for why a rule does *not* fire.
   → `four_pulse_thresholds`, `decision_sound` (`BeaconEvidence`).

4. **Split responsibility that the number alone cannot.** The same numeric record, with authority / effect / current-validity distinguished, resolves into eight distinct responsibility states; forgetting any one of them is provably un-decodable.
   → `no_decoder_after_omission`, `full_answers_separate` (`BeaconEvidence`).

5. **Carry the verdict across expiry and across organizations — and show what breaks if you don't.** Preserving every currently-valid joined result is provably *insufficient* once evidence is withdrawn: the keyed correspondence must be kept. There is a necessary-and-sufficient condition for sound succession and the minimal information to restore it; obligations open at a boundary persist through lineage updates; and a failed or pending resource re-check blocks finalization however favorable the number is.
   → `current_rows_insufficient`, `staged_verdict_exact`, `handoff_exact` (`ResponsibilityHandoff`), `live_and_withdrawn_finalization`, `local_upper_iff_same_probes`, `actual_responses_need_three_bits`, `resource_block_survives_handoff` (`EvidenceToHandoff`), `history_has_endpoint`, `merge_preserves_sources`, `recheck_blocks_finalization` (`ObligationLineage`).

No single step is claimed to be unprecedented. The point is that the **whole chain — from generating the finite evidence to settling responsibility after it expires — is now one concrete, reproducible, machine-checked object** an outside reviewer can run and try to break.

## Existing finite-observation and handoff results

The finite-observation construction connects the observation to the responsibility that rides on it through the following theorems (all in `EvidenceToHandoff`):

| Theorem | What it establishes |
|---|---|
| `minimum_two` | In the limited model, two observations are decisive and no single observation is. |
| `verified_endpoints` | A certificate that verifies yields a recomputed guarantee interval that actually contains the true coefficient — soundness of the replayed evidence. |
| `high_iff_withdrawn` | A counterexample to the guarantee is reachable in the base model **iff** some evidence has been withdrawn: expiry revives exactly what live evidence excluded. |
| `handoff_matches_raw` | The certificate-based verdict after succession matches the direct, case-by-case verdict. |
| `reachable_reviews` | Across all eight withdrawal states, the current review is `nonApplicable` while evidence is live and `hold` once any is withdrawn; a historical packet cannot certify a new generation's live review. |

The last four are what separate *an observation technique* from *a responsibility-assurance substrate*: the evidence is generated, its recomputation is sound, its expiry is accounted for, and its verdict survives being carried across a boundary.

## Cross-assurance extension

`CrossAssurance.lean` connects the same Beacon residual and contraction calculation to **three explicitly different questions**: a bound on one execution's state, the influence of an AI intervention measured between two executions, and the influence of a cyber intervention measured between two executions. “AI assurance” and “cyber assurance” here name these specified influence properties; they do not stand for general model quality or all possible attacks.

The extension keeps four distinctions explicit:

- A numeric guarantee does not create authority, approval, current evidence, execution records, or effect evidence. These are separate conditions at the responsibility boundary.
- A bound on one state is not a bound on the difference between two executions. The paired theorems use the actual intervention and its stated counterfactual on the same plant, with the same starting state and other inputs held fixed.
- A withdrawn assumption changes the admissible cases. A certificate from the old case set cannot continue to certify the enlarged set without a fresh check.
- The new numeric results derive from `beacon_static`, `beacon_contraction`, `state_invariant`, and the paired-trajectory induction. The desired safety and influence properties are conclusions, not assumptions of the end-to-end numeric result.

### General two-execution bound

For a common operator, write the integer-grid dynamics as

$$
D x_{t+1}=T_t x_t+D u_t,\qquad D z_{t+1}=T_t z_t+D v_t,\qquad D>0.
$$

If the row masses of $T_t$ are bounded by $C$, the initial discrepancy by $E$, and the input discrepancy at time $t$ by $\zeta_t$, the computed envelope is

$$
B_0=E,\qquad B_{t+1}=C B_t+D^{t+1}\zeta_t,\qquad
D^t\|x_t-z_t\|_\infty\le B_t.
$$

`paired_trajectory_bound` proves this for arbitrary finite dimension and horizon, including zero, with time-dependent operators and forcing. `beacon_paired_bound` obtains $D$ and $C$ from the existing kernel boxes. For two different operators, `model_paired_bound` retains the additional term $D^t\delta_t X_t$; `beacon_model_paired_bound` derives the model mismatch from the boxes and the state bound from `state_invariant`. The state and input grid must represent the whole finite trajectory exactly. `pairedNumerator_add` and `pairedNumerator_mono` make summed omission budgets and their monotonicity explicit.

### Concrete two-step example

Use two coordinates, the same Beacon interval matrix in all four runs, radius zero, and one static observation iteration. In the doubled kernel grid,

$$
D=38307648433896,\quad C=6304775962688,\quad
\rho=C/D=\frac{788096995336}{4788456054237}<\frac16.
$$

An independent prior of 8 and zero, noise-free initial observations give the conservative static bound $16\rho<4$. The reference input is $(3,3)$; its state stays within 4 because $4\rho+3<4$. The intervention bits $a,c_1,c_2$ generate these inputs at each step:

| Run | Input |
|---|---|
| Actual | $(3+c_1+c_2,\ 3+a)$ |
| AI intervention removed | $(3+c_1+c_2,\ 3)$ |
| Cyber intervention removed | $(3,\ 3+a)$ |
| Both removed | $(3,\ 3)$ |

Live joint evidence permits only $c_1+c_2\le1$. Its withdrawal permits all three-bit inputs. The **joint** set is retained: treating the two cyber bits as independent while retaining a budget of 1 would be unsound. Simultaneous omitted effects consume their combined budget.

| Claim, at every time $0\le t\le2$ | Live joint evidence | After that evidence is withdrawn |
|---|---|---|
| State magnitude $\le7$ | Certified | Certified: $4+2(1+\rho)<7$ |
| AI influence $\le5/4$ | Certified: $1+\rho<5/4$ | Certified with the same bound |
| Cyber influence $\le3/2$ | Certified: $1+\rho<3/2$ | Not uniformly certified; a concrete admissible witness has influence 2 |

The cyber witness keeps the runs equal through the first step and then permits both cyber bits at the second step. Their difference is exactly $(2,0)$, independently of the common matrix. The witness refutes a universal guarantee after withdrawal; it is **not** evidence that an actual incident occurred.

The concrete Lean inequalities quantify over every integer matrix numerator in the declared doubled Beacon boxes at matrix scale `s = 1`, and every finite trajectory on an arbitrary positive common state grid. This is far larger than the 81 sampled matrices, but is not a theorem over every real matrix in the intervals. The general `beacon_paired_bound` separately allows every positive matrix scale `s`. Separately, `verify_cross_assurance.py` checks exact rational executions with initial state zero: three values for each of four matrix entries give 81 matrices; two steps give **5,184** full cases, **2,916** live cases, and **2,268** newly admitted cases. This enumeration is a reproducible diagnostic, not the proof of the general bound.

### Evidence, new duties, and succession

The receiver recomputes bounds for the declared context and active dependencies. Context and dependency binding includes the model, observations and calibration, rules and thresholds, horizon, evidence identity/content, and generation. Expired or changed dependencies require a new certificate. An alternative currently valid justification can support a new certificate; it does not revive the expired one. `finiteReview` distinguishes an empty admissible set, and the Python receiver separately checks consistency. In Lean, `Realization` supplies a reachable model with primitive interval, observation, input, and dynamics facts. `verify` checks recomputation and binding; its Boolean result alone does not establish those primitive facts or nonemptiness.

A failed current check generates a review duty in the current `Lineage.Epoch`. The lineage adapter enrolls the generated duties together with existing duties before transfer. `history_has_endpoint` then traces each enrolled source through an arbitrary finite authorized history, retaining open successors or authorized historical closure. At each later change of evidence, the caller recomputes and enrolls again. The theorem tracks the duties generated at a checked boundary through an arbitrary finite history; it does not silently revalidate the original certificate at every future epoch. A later withdrawal creates a new duty; it does not erase a previously closed endpoint. The trust boundary remains explicit: `Credential` stores actual recipient-supplied records, including kind, full binding, current validity, trust, and assertion flags. `recorded_closure_has_evidence` proves the existence of a matching current record for attribution, authority, approval, authenticity, execution, and effect whenever closure succeeds. The external registry must justify those records and flags; the numeric theorem does not prove signatures or establish real-world authority.

`receive` checks the packet against the recipient’s current snapshot, checks the epoch, and enrolls generated duties before evaluating the result. A rejected packet or epoch returns outer `none`; this is separate from the no-compatible-case meaning of an empty numeric set.

The result handoff transmits one rule margin per assurance domain; a held rule contributes a positive failure marker. These are policy scores, not physical loads. `result_closure_sound` connects the recomputed certificate and keyed verdict to all three numeric claims, the actual required credential records, the absence of declared open duties, and resource readiness.

Shared-key handoff uses `handoff_exact` only when a key permits the required full product of local possibilities. With arbitrary correlation, the available claim is the conservative upper bound in `conservative_keyed_bound`, unless keys are refined to preserve the joint possibilities.

| Theorem in `CrossAssurance` | Connection it checks |
|---|---|
| `Concrete.observed_initial_bound`, `Concrete.safety_bound` | The old static observation theorem supplies the prior used by the dynamic safety proof. |
| `Concrete.ai_bound`, `Concrete.cyber_live` | Distinct paired executions satisfy their own influence thresholds. |
| `Concrete.withdrawal_counterexample` | Removing the joint exclusion admits a realizable cyber violation. |
| `verified_omission_sound` | A recomputed current certificate plus a primitive realization proves the claimed omission. |
| `cross_assurance_end_to_end` | The same current packet drives sound omissions, enrollment of new duties, preservation of old duties through any accepted finite history, exact keyed result evaluation, and the conditions for closure. |
| `received_closure_sound` | The receiver checks the packet and epoch and enrolls duties before it can conclude all three guarantees, current independent records, no old or newly generated open duties, and resource readiness. |
| `result_closure_sound`, `recorded_closure_has_evidence` | A successful result verdict entails all three derived guarantees, current scope-matching records for the independent gates, no declared open duties, and resource readiness. |
| `stale_snapshot_rejected`, `incremental_equals_full`, `reused_verified_equals_full` | Current snapshot binding and equivalence of the specified reuse policy, including actual local values from a previously verified packet, to recomputation. |
| `joint_handoff_exact` | Exact keyed reconstruction after a complete joint scenario is retained as the key. |

The `Fixture` namespace constructs inhabited live and withdrawn realizations and exercises actual issuance and receipt. It proves a successful live result, a reachable withdrawn cyber violation, rejection when any independent credential is missing, and rejection of tampered, stale, or wrong-generation packets. Thus the positive pipeline is not supported only by potentially inconsistent assumptions.

The Lean certificate receiver recognizes a fixed model/rule schema: two coordinates, matrix scale 1, horizon 2, a prior of 8 with zero noise-free initial reports for the safety branch, and thresholds 7, 5/4, and 3/2. Evidence bodies are bound as provenance; parsing them into those fixed primitive facts is part of the external registry contract represented by `Realization`. Changed or unsupported schema identifiers are not silently interpreted as these rules. The separate Python evaluator accepts explicit limits and finite horizons and recomputes their bounds; that broader executable interface is not a claim that the concrete Lean certificate theorem has those extra parameters.

The three-domain example shows reusable mathematical work and fewer conditional review duties in the specified model. The Python incremental checker deliberately performs full recomputation as its comparison oracle, so its reuse labels are not a runtime-savings measurement. It does not establish a universal economic advantage; obtaining, authenticating, storing, and revalidating the shared evidence also has a cost. ADIC and VPI remain application connections, not additional Lean package dependencies.

## Assurance as evidence grows and changes

[`AssuranceEvolution.lean`](ResponsibilityOS/AssuranceEvolution.lean) extends the chain above without changing the existing nine proof modules. Its question is how accumulated evidence can justify previously unseen actions, retain valid knowledge through change, and preserve domain-local guarantees and responsibility. The new receiver supplements the existing fixed-schema `CrossAssurance` receiver; it does not relax that receiver's supported-model checks.

| Package | Established construction | Principal results in `AssuranceEvolution` |
|---|---|---|
| P1 — judgment and experience | An interval supports both acceptance and refutation of the declared numerical criterion. Valid additional evidence tightens the envelope, so both justified sets grow. Empty, inconsistent and stale inputs are distinct from numerical uncertainty. | `checkedReview_sound`, `checkedEnvelope`, `envelope_two_sided_growth` |
| P2 — generalization | Certified signed response increments generate directed influence bounds. Finite observations give lower and upper envelopes; both endpoints are feasible in the declared directional-function relaxation. | `signed_responses_influenced`, `envelope_sound`, `envelope_extremal`, `BeaconCase.observed_terminal` |
| P3 — change | A threshold change reuses numerical evidence under a new rule binding. A derived model-change budget widens the interval before a new verdict is issued. | `widen_sound`, `BeaconCase.model_change_score_bound`, `Integration.certified_physical_interval_sound`, `Integration.Fixture.changed_model_receipt` |
| P4 — sufficient information | A deterministic support-aware reduction preserves the exact optional bounds under every withdrawal. Summary sufficiency is relative to the permitted queries; bounded omitted effects permit a finite feature table. | `prune_preserves_bound`, `query_complete_summary`, `feature_residual_sound`, `all_bit_queries_require_injection` |
| P5 — independent guarantees | Separate physical, scalar AI and discrete command models share a receiver contract. Reusing a verified local value on an unchanged complete dependency view equals recomputation. Shared dependencies still propagate failure. | `Integration.reused_verified_equals_full`, `Integration.refresh_equals_full`, `Integration.received_closure_sound` |
| P6 — evidence to responsibility | Primitive Beacon observations and dynamics supply the same learned interval that is issued and received; old and newly generated duties retain endpoints through every authorized finite continuation. | `Integration.observed_received_end_to_end`, `Integration.received_history_preserves_sources` |

All values use declared integer or rational scales. The envelopes are

$$
L(x)=\max_i\{l_i-d(x,x_i)\},\qquad
U(x)=\min_i\{u_i+d(x_i,x)\}.
$$

Here the directed distance and the observation intervals must be certified, and the observations must be nonempty and jointly consistent. `U ≤ threshold` certifies the numerical criterion; `threshold < L` refutes it; the remaining ordered intervals are unresolved. Tightness is relative to functions satisfying these observations and influence bounds. It is not an optimality theorem for every physical model or an assertion that all unmeasured actions can eventually be classified.

### A small public-kernel example

The normalized operator

$$
T=\begin{pmatrix}1/8&-1/9600\\-1/9600&1/8\end{pmatrix}
$$

comes from a matrix inside the public Beacon boxes. With zero initial state and inputs `(c,0)` then `(0,5)`, for `c = 0,…,10` its terminal maximum magnitude is `5 − c/9600`. On scale 9600, the score is `48000 − c`, the threshold is `47996`, and `d(x,y)=max(x−y,0)` is a valid directed bound. The initial zero state can itself be derived by the existing `beacon_static` theorem from exact zero observations and the stated one-grid-unit prior; it is not an assumed final safety score.

| Certified sample actions | Accept | Refute criterion | Unresolved |
|---|---:|---:|---:|
| `0` | 0 | 4 | 7 |
| `0, 10` | 7 | 4 | 0 |

On the **nine unobserved actions** `1,…,9`, the second row gives six accepted and three refuted cases. An independent shortest-path difference-constraint implementation produces the same bounds. Contractivity alone would not justify a monotonic-increasing risk assumption: that mistake would wrongly exclude all seven valid actions in this example.

The fully specified primitive model also permits direct evaluation of every action. The learning comparison therefore concerns the explicitly limited observation-and-influence contract; it is not a proof that two samples are necessary when the complete model is available.

The same sources carry their withdrawal supports into the compression and receiver checks. A midpoint sample supported by both endpoint sources is redundant; deleting its lower and upper index terms leaves four terms instead of six and preserves the bounds in all four withdrawal states, including the empty state. A different public-box example proves why a shared temporal response cannot be retained after its equality premise is withdrawn.

`Integration.Compressed.issueCompressed` uses that reduced index to construct the actual packet. Its packet and receipt equal the full version, including the changed-model interval widening. A concrete model and input change has a proved budget of `106/9600`; the old threshold becomes unresolved, and a fresh, explicitly changed threshold can pass. An already enrolled review duty still requires authorized resolution.

The heterogeneous receiver handles three specified properties: this physical score, an AI influence bound from two executions of a scalar half-decay system, and the absence of an executed erase command under a certified finite sandbox. These are different state spaces and proof obligations. They are not general guarantees about all AI behavior or all cyber attacks. The composed result still requires every mandatory domain, actual current credentials, no unresolved declared duty, and a successful required resource check.

## Why this matters

The intended value has four related dimensions. Each has a mathematical condition and a practical limit:

- **Resilience to change:** preserve the underlying judgment origin while re-evaluating rules, models and evidence. A stable purpose does not authorize reuse of stale certificates; model changes require a certified correspondence and change bound.
- **Human comprehensibility:** present a common judgment, its reasons and remaining duties, with references to the underlying witnesses and responsible scope. The query-sufficiency results explain which distinctions must survive simplification. Human understanding and review time have not been measured.
- **Applicability across domains:** use a common evidence-to-judgment-to-duty contract while each domain supplies its own mathematical model and proof. A finite cyber command model is not generated by the numerical Beacon kernel.
- **Independence of guarantees:** an unrelated local change leaves a guarantee's complete relevant view unchanged. A real shared dependency can affect several guarantees, and a composed operation can be blocked even when other individual guarantees remain valid.

Within fixed semantics, experience can enlarge both justified acceptance and justified refutation, retaining more legitimately available choices. Bounded residual effects can keep the decision representation small while the underlying situation grows. Neither result implies constant total work or preservation of arbitrary future queries. Potential economic benefits concern observation, review and change management; this release measures finite decisions and index sizes, not acquisition costs, human effort or total economic superiority. Adaptability, interoperability and evidence reuse remain parts of this objective.

## Contents

| File | What it is |
|---|---|
| `research_report_ja.md` | The research report (Japanese): full statements, proofs, prior-work comparison (§6), scope and refutation routes (§6.2), assumptions (Appendices A–B). |
| `verify_beacon_evidence.py` | Reproduces the §3 construction: rational evidence from the Beacon kernel, identification margin, threshold decisions, and the eight-state responsibility refinement. |
| `verify_responsibility_handoff.py` | Reproduces the §5 comparison: same-evidence / different-verdict counterexamples, the succession condition, equivalence to shared-key max-plus (92,160 cases, 0 mismatch), and the obligation-history check. |
| `verify_cross_assurance.py` | Checks the two-step three-domain example, correlated-input withdrawal, certificate replay and negative cases, and current-duty handling with exact rational arithmetic. |
| `verify_assurance_evolution.py` | F01–F10: independent exact oracles, a strong same-information baseline, learning, withdrawal, compression, changes, heterogeneous reception, lineage and the `--audit-lean` mode. |
| `ResponsibilityOS/CrossAssurance.lean` | Three-domain guarantees and the connection between current evidence, conditional review duties, and responsibility succession. |
| `ResponsibilityOS/AssuranceEvolution.lean` | Directed generalization, evidence evolution, support-aware compression, domain-local reception and the concrete Beacon-to-lineage connection. |
| `ResponsibilityOS.lean`, `ResponsibilityOS/` | The Lean 4 proofs. The root module imports the whole library. |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean 4.19.0 project; all proof dependencies ship with the Lean distribution. |
| `.github/workflows/verify.yml` | CI: builds the Lean project, runs all four Python scripts and audits the listed assurance-evolution proof dependencies on every push / pull request. |

In the report, the circled labels ③ and ④ correspond to `verify_beacon_evidence.py` and `verify_responsibility_handoff.py`.

## Reproduce

**Python** (standard library only, no network, exact rational arithmetic):

```sh
python3 verify_beacon_evidence.py
python3 verify_responsibility_handoff.py
python3 verify_cross_assurance.py
python3 verify_assurance_evolution.py
```

The scripts reuse the existing Beacon and handoff definitions. Run all four **from the repository root**. F01–F10 are small reproducible regressions; they do not reproduce every larger exploratory study discussed elsewhere.

**Lean** (Lean 4.19.0, pinned via `lean-toolchain`, no external packages):

```sh
lake build --wfail
lake env lean -DwarningAsError=true ResponsibilityOS/AssuranceEvolution.lean
python3 verify_assurance_evolution.py --audit-lean
```

CI builds with warnings treated as errors, runs the four Python checks, and executes the axiom audit. The audit creates a temporary input, checks every explicitly listed declaration, and fails on a missing declaration, an empty audit list, a failed compiler, or any transitive axiom outside `propext`, `Classical.choice` and `Quot.sound`. Its scope is the maintained declaration list in the verifier, not a claim to have audited every declaration in the Lean distribution. Local validation of these files is separate from a future GitHub Actions run after they are committed.

## What is — and is not — claimed

**Claimed.** A specific finite-model construction of the chain above, verified two ways: reproducible rational-arithmetic checks, and machine-checked Lean theorems with no `sorry`, no `axiom`, and no `native_decide`.

**Scope and inputs.**

- The **continuous-kernel integral enclosures are inputs** (computed by validated rational numerics in Python). Lean checks everything downstream of them, not the integral itself.
- The dynamics formalized in Lean are **discrete-time** (contraction, state invariance, finite-horizon trajectory error) built from the same Beacon matrix. The continuous-time dissipation argument stays in the report's prose and is **not** part of the Lean.
- **General vs. limited-model scope.** The static margin and energy bound, the discrete-time contraction / state-invariance / finite-horizon trajectory-error bounds, the tail estimate, and the handoff reconstruction equivalence are **general theorems** — arbitrary finite dimension / horizon, within their stated hypotheses (`uniform_row_margin`, `uniform_pulse_energy`, `state_invariant`, `trajectory_error_bound`, `paired_trajectory_bound`, `model_paired_bound`, `one_sided_tail`, `handoff_exact`, `staged_verdict_exact`). The **exact** observation minimality (`minimum_two`) and the full eight-withdrawal-state results (`high_iff_withdrawn`, `reachable_reviews`) are proved in **small finite models with explicit independence assumptions**.
- The new directional-envelope and support-preserving pruning results quantify over arbitrary finite observation lists under their assumptions. The new receiver recognizes explicitly implemented local models; an unsupported model name is not a proof adapter. The origin's purpose, truthful observations, complete dependencies, current registry status, and authority records still require external justification.
- A lower bound above a threshold refutes the **declared score criterion**. If that score is a scenario maximum, this does not say that every scenario fails. One possible bad world prevents a universal guarantee; it is not an observed incident. `required` names a numerical review obligation, not a universal execution prohibition. `hold`, rejected evidence and completed responsibility are separate states.

**Not established.**

- *Reconstructibility, stated precisely:* the **verdict computation of the §5 handoff finite model** is reproducible by shared-key max-plus / semiring calculus given the same keyed information (`handoff_exact`, `staged_verdict_exact`, confirmed across 92,160 cases). This concerns the handoff verdict **only** — not evidence generation, not the dynamic bounds, not the construction as a whole. The contribution is *which relations must be preserved and the cost of discarding them*, not a new computational capability.
- The two-step cross-assurance instance is a bounded mathematical model. Its state and intervention-influence bounds do not establish general AI reliability, cryptographic authenticity, complete attack coverage, or validity of the model for a physical installation.
- A fixed judgment origin does not prove an unchanging numerical threshold or representation, independence from shared inputs, constant total complexity, or an end to every trade-off. Finite feature compression preserves only the specified query distinctions and certified residual budget; audit originals and future-relevant provenance remain necessary.
- The shortest-path baseline is exactly equivalent on the new same-information fixtures. Adaptive shielding, safe exploration, mixed-monotone abstraction and assumption-based support management provide substantial related work; see report §6.3. These regressions do not demonstrate a unique computational capability or measure human comprehensibility or overall lifecycle cost.
- The novelty of a general mathematical principle, historical priority, and a general cost advantage over existing approaches have not been established by this study.
- Patent novelty and inventive step are not assessed by this report. The reconstructibility of a verdict does not, by itself, establish that the overall technical construction was obvious over the prior art.
- The foundational Beacon preprints are author-published and not peer-reviewed; §3.1 of the report corrects an error in one of them.
- This is a self-evaluation and has not been independently reviewed. **That is the next step — and this repository exists to make it cheap.**

For the full comparison with prior work and the explicit ways to refute these claims, see §6 and §6.2 of the report.

## How to cite

> AI Assurance, Inc. (2026). *Responsibility OS: Mathematical Foundations — Beacon, Finite Closure, and the Preservation of Assurance Semantics.* GitHub repository.

## Rights

Copyright © 2026 AI Assurance, Inc. All rights reserved. No copyright or patent license is granted beyond rights required by applicable law or GitHub's Terms of Service.

