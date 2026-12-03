# Responsibility OS — Mathematical Foundations

[![Verify Lean and Python](https://github.com/GhostDriftTheory/responsibility-os-foundations/actions/workflows/verify.yml/badge.svg)](https://github.com/GhostDriftTheory/responsibility-os-foundations/actions)

Beacon, finite closure, and the preservation of assurance semantics — with reproducible checks and machine-checked proofs.

This repository is a technical research report by AI Assurance, Inc., together with reproducible Python checks and a Lean 4 development. It is published to be inspected and, above all, **to be attacked** by external reviewers. It is a self-evaluation by the authors, not an independent peer review.

## The question

A finite measurement can prove that an operation meets a numeric criterion. A real decision needs more than that number: *who* was authorized to adopt the operation, whether that authority still held at execution, whether the intended effect actually occurred, and whether the result may still be relied on after the evidence that justified it has expired.

So the question this work takes seriously is:

> **Given only finite observation and finite computation, how far can we settle assurance *and* the responsibility that rides on it — and exactly what must be preserved to carry a verdict from one stage, boundary, or organization to the next?**

The interesting part is not that a finite certificate exists, but *how you generate the finite evidence a given assurance goal actually needs*, and *what you are allowed to decide with it afterwards*.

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

## Machine-checked headline results (this update)

The update turns the later half of the chain — not just the observation, but the responsibility that rides on it — into checkable theorems (all in `EvidenceToHandoff`):

| Theorem | What it establishes |
|---|---|
| `minimum_two` | In the limited model, two observations are decisive and no single observation is. |
| `verified_endpoints` | A certificate that verifies yields a recomputed guarantee interval that actually contains the true coefficient — soundness of the replayed evidence. |
| `high_iff_withdrawn` | A counterexample to the guarantee is reachable in the base model **iff** some evidence has been withdrawn: expiry revives exactly what live evidence excluded. |
| `handoff_matches_raw` | The certificate-based verdict after succession matches the direct, case-by-case verdict. |
| `reachable_reviews` | Across all eight withdrawal states, the current review is `nonApplicable` while evidence is live and `hold` once any is withdrawn; a historical packet cannot certify a new generation's live review. |

The last four are what separate *an observation technique* from *a responsibility-assurance substrate*: the evidence is generated, its recomputation is sound, its expiry is accounted for, and its verdict survives being carried across a boundary.

## Why this matters

The construction is aimed at four practical properties. These are the value the structure is **designed to enable**, stated as motivation — not as proven empirical or economic results (see *What is — and is not — claimed*):

- **Verification economy** — deriving the evidence actually required by an assurance goal is designed to reduce unnecessary observation and verification, while enabling the reuse of valid evidence across stages and compatible rule changes without lowering the assurance level.
- **Adaptability** — the same evidence answers different threshold rules and survives rule changes, with an explicit *hold* when the interval is no longer sharp enough.
- **Cross-industry applicability** — the Beacon × finite-closure mathematical structure is designed for reuse across domains wherever the required residual bounds and assurance conditions can be established, rather than being tied to a single industry-specific implementation.
- **Interoperability** — the succession machinery is built to carry assurance evidence across organizational boundaries and generations, re-checking what must be re-checked instead of discarding it.

## Contents

| File | What it is |
|---|---|
| `research_report_ja.md` | The research report (Japanese): full statements, proofs, prior-work comparison (§6), scope and refutation routes (§6.2), assumptions (Appendices A–B). |
| `verify_beacon_evidence.py` | Reproduces the §3 construction: rational evidence from the Beacon kernel, identification margin, threshold decisions, and the eight-state responsibility refinement. |
| `verify_responsibility_handoff.py` | Reproduces the §5 comparison: same-evidence / different-verdict counterexamples, the succession condition, equivalence to shared-key max-plus (92,160 cases, 0 mismatch), and the obligation-history check. |
| `ResponsibilityOS.lean`, `ResponsibilityOS/` | The Lean 4 proofs. The root module imports the whole library. |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean 4.19.0 project; all proof dependencies ship with the Lean distribution. |
| `.github/workflows/verify.yml` | CI: builds the Lean project and runs both Python scripts on every push / pull request. |

In the report, the circled labels ③ and ④ correspond to `verify_beacon_evidence.py` and `verify_responsibility_handoff.py`.

## Reproduce

**Python** (standard library only, no network, exact rational arithmetic):

```sh
python3 verify_beacon_evidence.py
python3 verify_responsibility_handoff.py
```

The two scripts are coupled (the handoff script imports the beacon script), so run both **from the repository root**.

**Lean** (Lean 4.19.0, pinned via `lean-toolchain`, no external packages):

```sh
lake build
```

CI runs `lake build` with warnings treated as errors, plus both Python scripts, on every push and pull request.

## What is — and is not — claimed

**Claimed.** A specific finite-model construction of the chain above, verified two ways: reproducible rational-arithmetic checks, and machine-checked Lean theorems with no `sorry`, no `axiom`, and no `native_decide`.

**Scope and inputs.**
- The **continuous-kernel integral enclosures are inputs** (computed by validated rational numerics in Python). Lean checks everything downstream of them, not the integral itself.
- The dynamics formalized in Lean are **discrete-time** (contraction, state invariance, finite-horizon trajectory error) built from the same Beacon matrix. The continuous-time dissipation argument stays in the report's prose and is **not** part of the Lean.
- **General vs. limited-model scope.** The static margin and energy bound, the discrete-time contraction / state-invariance / finite-horizon trajectory-error bounds, the tail estimate, and the handoff reconstruction equivalence are **general theorems** — arbitrary finite dimension / horizon, within their stated hypotheses (`uniform_row_margin`, `uniform_pulse_energy`, `state_invariant`, `trajectory_error_bound`, `one_sided_tail`, `handoff_exact`, `staged_verdict_exact`). The **exact** observation minimality (`minimum_two`) and the full eight-withdrawal-state results (`high_iff_withdrawn`, `reachable_reviews`) are proved in **small finite models with explicit independence assumptions**.

**Not established.**
- *Reconstructibility, stated precisely:* the **verdict computation of the §5 handoff finite model** is reproducible by shared-key max-plus / semiring calculus given the same keyed information (`handoff_exact`, `staged_verdict_exact`, confirmed across 92,160 cases). This concerns the handoff verdict **only** — not evidence generation, not the dynamic bounds, not the construction as a whole. The contribution is *which relations must be preserved and the cost of discarding them*, not a new computational capability.
- The novelty of a general mathematical principle, historical priority, and a general cost advantage over existing approaches have not been established by this study.
- Patent novelty and inventive step are not assessed by this report. The reconstructibility of a verdict does not, by itself, establish that the overall technical construction was obvious over the prior art.
- The foundational Beacon preprints are author-published and not peer-reviewed; §3.1 of the report corrects an error in one of them.
- This is a self-evaluation and has not been independently reviewed. **That is the next step — and this repository exists to make it cheap.**

For the full comparison with prior work and the explicit ways to refute these claims, see §6 and §6.2 of the report.

## How to cite

> AI Assurance, Inc. (2026). *Responsibility OS: Mathematical Foundations — Beacon, Finite Closure, and the Preservation of Assurance Semantics.* GitHub repository.

## Rights

Copyright © 2026 AI Assurance, Inc. All rights reserved. No copyright or patent license is granted beyond rights required by applicable law or GitHub's Terms of Service.

