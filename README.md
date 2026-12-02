# Responsibility OS — Mathematical Foundations

[![Verify Lean and Python](https://github.com/GhostDriftTheory/responsibility-os-foundations/actions/workflows/verify.yml/badge.svg)](https://github.com/GhostDriftTheory/responsibility-os-foundations/actions)

**Beacon, Finite Closure, and the preservation of assurance semantics — with comparative analysis and reproducible verification.**

This repository accompanies a technical research report by AI Assurance, Inc. It documents the mathematical core of the *Responsibility OS* and provides two self-contained Python programs for the numerical checks and a Lean 4 development for the theorems listed below. It is published to make the constructions inspectable and to invite independent, adversarial review.

> This is a technical **self-evaluation by the authors, not an independent peer review.**

## The question

Suppose a finite set of observations proves that an operation meets a numeric criterion. That proof answers only *part* of what a later decision needs: who was authorized to adopt the operation, whether the authorization still held at execution time, whether the intended effect actually occurred, and whether the result may still be used after its supporting evidence has expired.

The Responsibility OS addresses: **given such finite evidence, what may be decided with it, and how is the evidence passed to later stages (adoption → execution → finalization → cross-boundary succession) without erasing the distinctions those later decisions require?**

Three ingredients:

- **Beacon** ties an assurance goal to a finite observation window and target.
- **Finite closure** gives conditions under which the part you did not directly verify cannot overturn the conclusion.
- **Responsibility OS** maps that conclusion to the objects, authority, timing, effects, and change-conditions under which it may be used.

## Why this mathematical structure matters

The significance of combining Beacon and Finite Closure within the Responsibility OS lies in connecting evidence design, mathematically justified omission, execution verification, and responsibility succession through a common mathematical structure.

Rather than introducing separate mechanisms for each assurance task, this architecture provides a common foundation for:

- **Verification economy:** reducing unnecessary observation and verification while preserving the intended assurance.
- **Adaptability:** determining whether previous assurance and omission remain justified when regulations, standards, or operating conditions change.
- **Cross-industry applicability:** applying the same assurance structure across physical systems, information systems, and organizational decision-making.
- **Interoperability:** transferring and reusing assurance evidence across organizational and system boundaries under explicit validity conditions.

Sections 3.3 and 5.1–5.4 demonstrate specific mathematical properties supporting this architecture, including threshold re-evaluation, evidence withdrawal, and responsibility succession.

These capabilities are intended as consequences of the unified mathematical structure rather than independently added functions. Their general economic and operational advantages remain subjects of comparative evaluation.

## Contents

| File | What it is |
|---|---|
| `research_report_ja.md` | The research report (Japanese). Full statements, proofs, prior-work comparison, and scope. |
| `verify_beacon_evidence.py` | Reproduces §3: rational evidence from the Beacon kernel; identification margin μ = 39/6400; three threshold decisions; the strict responsibility refinement (1 numeric class → 8). |
| `verify_responsibility_handoff.py` | Reproduces §5: same-evidence / different-verdict counterexamples; a necessary-and-sufficient succession condition under expiry; equivalence to shared-key max-plus across 92,160 cases; an obligation-history check. |
| `ResponsibilityOS.lean` and `ResponsibilityOS/` | Lean proofs for the finite observation certificate, exact decisions, withdrawal-aware handoff, and obligation history. The root module imports the entire proof library. |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean 4.19.0 project. All proof dependencies ship with the Lean distribution. |

In the report, the circled labels ③ and ④ correspond to `verify_beacon_evidence.py` and `verify_responsibility_handoff.py` respectively.

## Reproducing the verification

### Continuous integration (GitHub Actions)

[`.github/workflows/verify.yml`](.github/workflows/verify.yml) builds the Lean project with its pinned toolchain and runs both Python verification scripts on every push and pull request, and on manual dispatch. In the repository's **Actions** tab, select **Verify Lean and Python** to inspect the results for each commit. Lean build warnings are treated as failures, and the workflow does not reuse cached build artifacts. Keep the `.github/workflows/` directory when uploading. The workflow checks the included finite models and proofs; a passing run does not establish patent novelty or validate a production deployment.

### Local verification

```sh
python3 verify_beacon_evidence.py
python3 verify_responsibility_handoff.py
```

Standard library only (Python 3.9+; the second script also runs on 3.8+). No arguments, no network access, no file writes. All bounds use exact rational arithmetic, so there is no floating-point error. Each script aborts with an error if any checked value fails; a clean run reproduces the values in Appendix A of the report.

### Machine-checked proofs

From the directory containing `lean-toolchain`, with Lean 4.19.0 and its matching Lake installed, run:

```sh
lake build
```

The default build checks all modules. It needs no additional Lean packages. Python checks run separately. The theorem names below are searchable in the indicated files; Appendix A of the [Japanese report](research_report_ja.md) explains the assumptions.

| Report | Lean module (under `ResponsibilityOS/`) | Theorem to inspect |
|---|---|---|
| §§3.2–3.3 | `BeaconEvidence.lean`, `RowMargin.lean`, `FourPulseRecovery.lean` | `uniform_row_margin`, `uniform_pulse_energy`, `from_rational_entry_boxes`, `four_pulse_thresholds` |
| §4.1 | `BeaconEvidence.lean` | `profiles_cardinality`, `no_decoder_after_omission` |
| §§4.2, 5.2 | `EvidenceDecoding.lean` | `exactDecoder_iff`, `upper_identifiable`, `exactSingletonSummary_separates` |
| §§5.1–5.2 | `ResponsibilityHandoff.lean`, `EvidenceToHandoff.lean` | `staged_verdict_exact`, `local_upper_iff_same_probes`, `live_and_withdrawn_finalization`, `actual_responses_need_three_bits`, `three_bits_answer_actual_queries` |
| §§5.3–5.4 | `ObligationLineage.lean`, `EvidenceToHandoff.lean` | `history_has_endpoint`, `merge_preserves_sources`, `resource_block_survives_handoff` |

**What enters the proofs.** The four rational intervals enclosing the continuous kernel integrals are inputs to Lean. The Python program computes them; the Lean proofs check the finite matrix and threshold arithmetic from those entries. For a four-by-four rational matrix and rational signal coefficients, membership in the sixteen entry intervals and the four measurement-error bounds imply the first-coefficient enclosure directly. Each matrix and signal may use its own positive common denominator. The same row margin bounds the squared observation energy for finite symmetric matrices on the stated integer scale. The handoff theorem assumes that a common key permits all active left/right pairings and that the recipient knows which evidence has been withdrawn. The history theorem assumes an authorized witness for each declared transfer or termination. The general decoder theorem uses classical choice to establish existence.

## Key results (within the specified finite models)

- A single observation margin yields **both** an identification bound and an energy lower bound (μ = 39/6400).
- Adding the responsibility questions — authority, effect, and current validity — **strictly refines** what the same numeric evidence can decide (1 class → 8).
- Under expiry, preserving *all currently valid joined results* is **insufficient**: if the keyed correspondence between cases is dropped, the post-expiry verdict cannot be recovered. The report gives a necessary-and-sufficient condition for sound succession, and the minimum information needed to restore it (⌈log₂ C(m, k)⌉ bits; 6 classes / 3 bits for m = 4, k = 2).

## Relation to prior work, and limitations

These are stated plainly, because they bound what this repository claims.

- **The limited-model verdicts are reconstructible by existing calculus.** The 92,160-case check confirms that shared-key **max-plus / semiring** computation reproduces the same decisions when given the same keyed information; the report also sketches embeddings into Proof-Carrying Data and Proof-Carrying Contracts. The contribution is therefore **not** a new computational capability.
- **What is claimed** is the *design*: which relations must be preserved (derived from the assurance goal), a quantification of what is lost when they are discarded, and the wiring of that evidence to generation, expiry management, re-verification, and execution control.
- **Not established:** a new general mathematical principle, historical priority, a general cost advantage, or patent novelty / inventive step. Reconstructibility of the verdicts does **not** show that the overall technical construction was obvious over the prior art; this report does not adjudicate any patent claim.
- The foundational Beacon preprints are author-published and not peer-reviewed. §3.1 of the report corrects an error in one of them. The external Lean projects cited in the report are separate from the proofs in this repository.
- Results hold in small finite models with explicit independence assumptions.

See §6 and Appendices A–B of the report for the full comparison and scope, and §6.2 for how the claims can be refuted.

## How to cite

> AI Assurance, Inc. (2026). *Responsibility OS: Mathematical Foundations — Beacon, Finite Closure, and the Preservation of Assurance Semantics.* GitHub repository.

## Rights

Copyright © 2026 AI Assurance, Inc. All rights reserved. No copyright or patent license is granted beyond rights required by applicable law or GitHub's Terms of Service.
