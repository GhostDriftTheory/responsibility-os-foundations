import ResponsibilityOS.ObservationClosure
import ResponsibilityOS.EvidenceToHandoff

/-!
# Shared bounds, distinct assurance claims, and renewed obligations

The executable layer below checks finite *joint* possibilities and recomputes
certificate contents. Its evidence registry is a trusted input boundary: a Boolean
does not prove a signature, authority, or a physical observation. The concrete
Beacon theorem later in this file states the corresponding primitive mathematical
assumptions explicitly. Numeric certification never manufactures authorization.

All integer quantities denote rational numerators on declared positive grids.
No claim is made about a continuous-time plant, unrestricted AI behavior, or
cryptographic authentication. A feasible counterexample refutes a universal
guarantee; it is not a record that an incident actually happened.
-/

namespace ResponsibilityOS.CrossAssurance
open ObservationClosure

/-! ## Finite joint semantics: no independence assumption -/

/-- Keep joint worlds satisfying every currently retained restriction. -/
def compatible (worlds : List α) (restrictions : List (α → Bool)) : List α :=
  worlds.filter fun x => restrictions.all (fun p => p x)

/-- Removing restrictions can only enlarge the admissible world set. The base
universe stays fixed; changing the plant or policy is not a pure withdrawal. -/
theorem withdrawal_expands (worlds : List α) (old new : List (α → Bool))
    (subset : ∀ p ∈ new, p ∈ old) {x : α}
    (hx : x ∈ compatible worlds old) : x ∈ compatible worlds new := by
  obtain ⟨hu, hc⟩ := List.mem_filter.mp hx
  apply List.mem_filter.mpr
  refine ⟨hu, List.all_eq_true.mpr ?_⟩
  intro p hp
  exact List.all_eq_true.mp hc p (subset p hp)

inductive Review where
  | nonApplicable | hold | noCase
  deriving DecidableEq, Repr

/-- `hold` is failure to establish a uniform guarantee, not an incident report.
An empty fiber is represented separately and never licenses an omission. -/
def finiteReview (limit : Int) (loads : List Int) : Review :=
  match Handoff.upperVerdict limit (Handoff.maximum loads) with
  | none => .noCase
  | some true => .nonApplicable
  | some false => .hold

theorem finite_review_sound (limit : Int) (loads : List Int)
    (ok : finiteReview limit loads = .nonApplicable) :
    loads ≠ [] ∧ ∀ x ∈ loads, x ≤ limit := by
  unfold finiteReview at ok
  rw [Handoff.threshold_exact] at ok
  cases loads with
  | nil => simp [Handoff.rawVerdict] at ok
  | cons x xs =>
    simp only [Handoff.rawVerdict] at ok
    have all : ((x :: xs).all fun y => decide (y ≤ limit)) = true := by
      cases h : ((x :: xs).all fun y => decide (y ≤ limit)) <;> simp [h] at ok ⊢
    exact ⟨List.cons_ne_nil _ _, fun y hy => of_decide_eq_true (List.all_eq_true.mp all y hy)⟩

theorem finite_review_complete (limit : Int) (loads : List Int)
    (present : loads ≠ []) (safe : ∀ x ∈ loads, x ≤ limit) :
    finiteReview limit loads = .nonApplicable := by
  unfold finiteReview
  rw [Handoff.threshold_exact]
  cases loads with
  | nil => exact False.elim (present rfl)
  | cons x xs =>
    have all : ((x :: xs).all fun y => decide (y ≤ limit)) = true :=
      List.all_eq_true.mpr (fun y hy => decide_eq_true (safe y hy))
    simp [Handoff.rawVerdict, all]

theorem feasible_violation_blocks_omission (limit : Int) (loads : List Int)
    (witness : x ∈ loads) (violation : limit < x) :
    finiteReview limit loads ≠ .nonApplicable := by
  intro ok
  have h := (finite_review_sound limit loads ok).2 x witness
  omega

/-- One joint key per complete scenario preserves a correlation. Each key has
a singleton product; it does not invent cross-scenario combinations. -/
def jointLeft (left : α → Int) : Handoff.Buckets α Unit := fun k _ => [left k]
def jointRight (right : α → Int) : Handoff.Buckets α Unit := fun k _ => [right k]

theorem joint_handoff_exact (worlds : List α) (left right : α → Int) :
    Handoff.maximum (worlds.map (fun w => left w+right w)) =
      Handoff.certificateUpper (Handoff.summarize (jointLeft left))
        (Handoff.summarize (jointRight right)) worlds [()] := by
  have eq : Handoff.rawTotals (jointLeft left) (jointRight right) worlds [()] =
      worlds.map (fun w => left w+right w) := by
    simp only [Handoff.rawTotals, Handoff.pairLoads, jointLeft, jointRight,
      List.flatMap_cons, List.flatMap_nil, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, List.append_nil]
    induction worlds with
    | nil => rfl
    | cons w ws ih => simp [ih]
  rw [← eq]
  exact Handoff.handoff_exact _ _ _ _

/-- The two marginal maxima cannot be paired in this correlated example. -/
theorem joint_is_not_marginal_product :
    Handoff.maximum ([((1 : Int), (0 : Int)), (0,1)].map (fun p => p.1+p.2)) = some 1 ∧
    Handoff.addLoads (some 1) (some 1) = some 2 := by decide

/-! ## Recomputed, context-bound local certificates -/

inductive Domain where
  | safety | ai | cyber
  deriving DecidableEq, Repr

def domains : List Domain := [.safety, .ai, .cyber]

inductive EvidenceKind where
  | matrix | prior | observation0 | observation1 | exclusive
  deriving DecidableEq, Repr

/-- Full current record, not just an identifier or a cached success flag.
`trusted` means the recipient's external authenticity check succeeded. -/
structure Evidence where
  id : String
  kind : EvidenceKind
  revision : Nat
  body : String
  trusted : Bool
  live : Bool
  deriving DecidableEq, Repr

/-- Subject/action, model and calibration identities, rules, epoch and horizon
are all bound. The numerical example supports dimension2, scale1, horizon2. -/
structure Binding where
  subject : String
  action : String
  owner : String
  model : String
  calibration : String
  rules : String
  generation : Nat
  dimension : Nat
  matrixScale : Nat
  horizon : Nat
  deriving DecidableEq, Repr

structure Snapshot where
  binding : Binding
  evidence : List Evidence
  deriving DecidableEq, Repr

def evidencePresent (es : List Evidence) (kind : EvidenceKind) : Bool :=
  es.any fun e => decide (e.kind = kind) && e.trusted && e.live

/-- The same-matrix, same-start relational claims need no absolute-state prior.
Only safety uses the initial observation certificate. Cyber additionally depends
on the joint exclusion, including its absence or withdrawal. -/
def dependencies : Domain → List EvidenceKind
  | .safety => [.matrix, .prior, .observation0, .observation1]
  | .ai => [.matrix]
  | .cyber => [.matrix, .exclusive]

structure ProofView where
  binding : Binding
  evidence : List Evidence
  deriving DecidableEq, Repr

def proofView (s : Snapshot) (d : Domain) : ProofView :=
  ⟨s.binding, s.evidence.filter (fun e => decide (e.kind ∈ dependencies d))⟩

def supported (b : Binding) : Bool :=
  decide (b.dimension = 2 ∧ b.matrixScale = 1 ∧ b.horizon = 2 ∧
    b.model = "beacon-128-interval-v1/two-state" ∧
    b.rules = "bounded-state-and-paired-influence/1")

def baseReady (v : ProofView) : Domain → Bool
  | .safety => evidencePresent v.evidence .matrix && evidencePresent v.evidence .prior &&
      evidencePresent v.evidence .observation0 && evidencePresent v.evidence .observation1
  | .ai => evidencePresent v.evidence .matrix
  | .cyber => evidencePresent v.evidence .matrix

def matrixDen : Int := 38307648433896
def contractionNum : Int := 6304775962688

/-- Upper bounds and limits have common denominator 4D. Safety uses the
unrestricted two-cyber-input budget, hence it does not depend on exclusivity. -/
def boundNumerator (v : ProofView) : Domain → Int
  | .safety => 4*(4*matrixDen+2*(matrixDen+contractionNum))
  | .ai => 4*(matrixDen+contractionNum)
  | .cyber => 4*(if evidencePresent v.evidence .exclusive then 1 else 2)*
      (matrixDen+contractionNum)

def limitNumerator : Domain → Int
  | .safety => 28*matrixDen
  | .ai => 5*matrixDen
  | .cyber => 6*matrixDen

structure LocalCertificate where
  view : ProofView
  domain : Domain
  upper : Int
  limit : Int
  review : Review
  deriving DecidableEq, Repr

def computeLocal (v : ProofView) (d : Domain) : LocalCertificate :=
  let b := boundNumerator v d
  let l := limitNumerator d
  let ok := supported v.binding && baseReady v d && decide (b ≤ l)
  ⟨v, d, b, l, if ok then .nonApplicable else .hold⟩

def issueLocal (s : Snapshot) (d : Domain) : LocalCertificate :=
  computeLocal (proofView s d) d

structure Certificate where
  snapshot : Snapshot
  safety : LocalCertificate
  ai : LocalCertificate
  cyber : LocalCertificate
  deriving DecidableEq, Repr

def issue (s : Snapshot) : Certificate :=
  ⟨s, issueLocal s .safety, issueLocal s .ai, issueLocal s .cyber⟩

/-- All fields, including supports and contents, are recomputed from the
recipient's current snapshot. No submitted endpoint is trusted on its own. -/
def verify (current : Snapshot) (packet : Certificate) : Bool := decide (packet = issue current)

theorem verified_recomputed {s : Snapshot} {p : Certificate} (ok : verify s p = true) :
    p = issue s := of_decide_eq_true ok

theorem verified_binding {s : Snapshot} {p : Certificate} (ok : verify s p = true) :
    p.snapshot = s := by rw [verified_recomputed ok]; rfl

theorem stale_snapshot_rejected {old current : Snapshot} (changed : old ≠ current) :
    verify current (issue old) = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact changed (verified_binding ok)

/-- A previously recomputed local proof can be reused only when its entire
dependency view is identical. The surrounding packet is always freshly issued. -/
def refreshLocal (old current : Snapshot) (d : Domain) : LocalCertificate :=
  if proofView old d = proofView current d then issueLocal old d else issueLocal current d

theorem refresh_exact (old current : Snapshot) (d : Domain) :
    refreshLocal old current d = issueLocal current d := by
  unfold refreshLocal
  split
  · rename_i eq
    simp only [issueLocal, eq]
  · rfl

def refresh (old current : Snapshot) : Certificate :=
  ⟨current, refreshLocal old current .safety, refreshLocal old current .ai,
    refreshLocal old current .cyber⟩

theorem incremental_equals_full (old current : Snapshot) : refresh old current = issue current := by
  simp only [refresh, refresh_exact, issue]

/-- Actual reuse of a local value from a previously verified packet. The
theorem below requires verification of that packet; an arbitrary cache is not
trusted. This specifies reuse eligibility, not a runtime or cost advantage. -/
def reuseLocal (previous : Certificate) (current : Snapshot) (d : Domain) : LocalCertificate :=
  let old := match d with
    | .safety => previous.safety
    | .ai => previous.ai
    | .cyber => previous.cyber
  if old.view = proofView current d then old else issueLocal current d

theorem reused_verified_equals_full (previous : Certificate) (old current : Snapshot)
    (verified : verify old previous = true) (d : Domain) :
    reuseLocal previous current d = issueLocal current d := by
  rw [verified_recomputed verified]
  cases d <;> dsimp only [reuseLocal, issue]
  all_goals
    split
    · rename_i same
      change proofView old _ = proofView current _ at same
      simp only [issueLocal, same]
    · rfl

theorem numeric_checks (v : ProofView) :
    boundNumerator v .safety ≤ limitNumerator .safety ∧
    boundNumerator v .ai ≤ limitNumerator .ai ∧
    (boundNumerator v .cyber ≤ limitNumerator .cyber ↔
      evidencePresent v.evidence .exclusive = true) := by
  cases h : evidencePresent v.evidence .exclusive <;>
    simp [boundNumerator, limitNumerator, matrixDen, contractionNum, h]

theorem issued_omission (s : Snapshot) (d : Domain)
    (ok : (issueLocal s d).review = .nonApplicable) :
    supported s.binding = true ∧ baseReady (proofView s d) d = true ∧
    boundNumerator (proofView s d) d ≤ limitNumerator d := by
  dsimp only [issueLocal, computeLocal] at ok
  split at ok
  · rename_i h
    simpa only [Bool.and_eq_true, decide_eq_true_eq, proofView, and_assoc] using h
  · contradiction

theorem cyber_omission_requires_joint_evidence (s : Snapshot)
    (ok : (issueLocal s .cyber).review = .nonApplicable) :
    evidencePresent (proofView s .cyber).evidence .exclusive = true :=
  (numeric_checks (proofView s .cyber)).2.2.mp (issued_omission s .cyber ok).2.2

/-! The concrete Beacon realization and lifecycle adapters follow. -/

namespace Concrete
open ObservationClosure

def D : Int := 38307648433896
def C : Int := 6304775962688

theorem denominator_value : diag 1 = D := by decide
theorem residual_value : uniformDelta 1 0 = C := by decide

private theorem abs_nonneg (a : Int) : 0 ≤ mag a := Int.ofNat_zero_le _
private theorem abs_mul (a b : Int) : mag (a*b) = mag a * mag b := by
  simp [mag, Int.natAbs_mul]
private theorem abs_of_nonneg {a : Int} (h : 0 ≤ a) : mag a = a :=
  Int.natAbs_of_nonneg h
private theorem abs_le {a b : Int} (lo : -b ≤ a) (hi : a ≤ b) : mag a ≤ b := by
  by_cases h : 0 ≤ a
  · simpa [abs_of_nonneg h] using hi
  · rw [mag, Int.ofNat_natAbs_of_nonpos (by omega : a ≤ 0)]
    omega
private theorem abs_add (a b : Int) : mag (a+b) ≤ mag a + mag b := by
  simpa [mag, Int.ofNat_add] using Int.ofNat_le.mpr (Int.natAbs_add_le a b)

/-- A one-step, radius-zero Beacon certificate reduces the independent prior
8 to a state bound 4. The state denominator `d` is arbitrary and positive.
The observation assumptions concern the rows actually used by the two
coordinate certificates; no final state estimate is supplied as a premise. -/
theorem observed_initial_bound (M : Nat → Nat → Int) (x : Nat → Int)
    (d : Int) (hd : 0 < d)
    (boxes : ∀ i ∈ List.range 2, ∀ k ∈ List.range 2, inBox 1 M i k)
    (prior : ∀ i ∈ List.range 2, mag (x i) ≤ 8*d)
    (obs : ∀ i ∈ List.range 2, dot (List.range 2) (M i) x = 0) :
    ∀ i ∈ List.range 2, mag (x i) ≤ 4*d := by
  intro i hi
  have b := beacon_static (List.mem_range.mp hi) 1 0 1 (by decide)
    M x (fun _ => 0) (8*d) 0 (by omega) (by decide) boxes prior
    (fun j hj _ => by simp [obs j hj, mag])
  dsimp only at b
  rw [denominator_value, residual_value] at b
  simp only [Int.pow_succ, geometric, Int.mul_zero, Int.pow_zero,
    Int.zero_add, Int.one_mul, Int.add_zero] at b
  have dz : dot (List.range 2)
      (weights (List.range 2) (op D (nominal 1 0))
        (fun k => if k = i then 1 else 0) D 1) (fun _ => 0) = 0 := by
    simp [dot, RowMargin.total, List.range_succ]
  rw [dz, Int.sub_zero, abs_mul, abs_of_nonneg (by decide : 0 ≤ D)] at b
  dsimp [D, C] at b
  omega

/-- Inputs use state units on the common denominator d. A and C are kept
separate so that the counterfactual changes exactly one channel. -/
def actualInput (d : Int) (a c₁ c₂ : Nat → Int) (t i : Nat) : Int :=
  if i = 0 then (3+c₁ t+c₂ t)*d else (3+a t)*d

def withoutAI (d : Int) (c₁ c₂ : Nat → Int) (t i : Nat) : Int :=
  if i = 0 then (3+c₁ t+c₂ t)*d else 3*d

def withoutCyber (d : Int) (a : Nat → Int) (t i : Nat) : Int :=
  if i = 0 then 3*d else (3+a t)*d

def baselineInput (d : Int) (_t _i : Nat) : Int := 3*d

def Step (M : Nat → Nat → Int) (x u : Nat → Nat → Int) : Prop :=
  ∀ t, t < 2 → ∀ i ∈ List.range 2,
    D*x (t+1) i = dot (List.range 2) (op D M i) (x t) + D*u t i

def Bits (a c₁ c₂ : Nat → Int) : Prop :=
  ∀ t, t < 2 →
    (0 ≤ a t ∧ a t ≤ 1) ∧ (0 ≤ c₁ t ∧ c₁ t ≤ 1) ∧ (0 ≤ c₂ t ∧ c₂ t ≤ 1)

def JointLive (c₁ c₂ : Nat → Int) : Prop := ∀ t, t < 2 → c₁ t+c₂ t ≤ 1

private theorem inputs_ai (d : Int) (hd : 0 ≤ d) (a c₁ c₂ : Nat → Int)
    (bits : Bits a c₁ c₂) (t : Nat) (ht : t < 2) (i : Nat) :
    mag (actualInput d a c₁ c₂ t i - withoutAI d c₁ c₂ t i) ≤ d := by
  have h := bits t ht
  by_cases e : i = 0
  · simp [actualInput, withoutAI, e, mag, hd]
  · have e' : actualInput d a c₁ c₂ t i - withoutAI d c₁ c₂ t i = a t*d := by
      simp [actualInput, withoutAI, e, Int.add_mul]
      omega
    rw [e', abs_mul, abs_of_nonneg h.1.1, abs_of_nonneg hd]
    have h' := Int.mul_le_mul_of_nonneg_right h.1.2 hd
    simpa using h'

private theorem inputs_cyber (d : Int) (hd : 0 ≤ d) (a c₁ c₂ : Nat → Int)
    (bits : Bits a c₁ c₂) (live : JointLive c₁ c₂) (t : Nat) (ht : t < 2) (i : Nat) :
    mag (actualInput d a c₁ c₂ t i - withoutCyber d a t i) ≤ d := by
  have h := bits t ht
  by_cases e : i = 0
  · have e' : actualInput d a c₁ c₂ t i - withoutCyber d a t i = (c₁ t+c₂ t)*d := by
      simp [actualInput, withoutCyber, e, Int.add_mul]
      omega
    rw [e', abs_mul, abs_of_nonneg (by omega : 0 ≤ c₁ t+c₂ t), abs_of_nonneg hd]
    have h' := Int.mul_le_mul_of_nonneg_right (live t ht) hd
    simpa using h'
  · simp [actualInput, withoutCyber, e, mag, hd]

private theorem inputs_baseline (d : Int) (hd : 0 ≤ d) (a c₁ c₂ : Nat → Int)
    (bits : Bits a c₁ c₂) (t : Nat) (ht : t < 2) (i : Nat) :
    mag (actualInput d a c₁ c₂ t i - baselineInput d t i) ≤ 2*d := by
  have h := bits t ht
  by_cases e : i = 0
  · have e' : actualInput d a c₁ c₂ t i - baselineInput d t i = (c₁ t+c₂ t)*d := by
      simp [actualInput, baselineInput, e, Int.add_mul]
      omega
    rw [e', abs_mul, abs_of_nonneg (by omega : 0 ≤ c₁ t+c₂ t), abs_of_nonneg hd]
    exact Int.mul_le_mul_of_nonneg_right (by omega) hd
  · have e' : actualInput d a c₁ c₂ t i - baselineInput d t i = a t*d := by
      simp [actualInput, baselineInput, e, Int.add_mul]
      omega
    rw [e', abs_mul, abs_of_nonneg h.1.1, abs_of_nonneg hd]
    exact Int.mul_le_mul_of_nonneg_right (by omega) hd

/-- Uniform bound for every prefix of the two-step window, including time zero.
It is obtained by specializing the general paired Beacon recurrence. -/
theorem paired_two_bound (M : Nat → Nat → Int) (x z u v : Nat → Nat → Int)
    (U : Int) (hU : 0 ≤ U)
    (boxes : ∀ i ∈ List.range 2, ∀ k ∈ List.range 2, inBox 1 M i k)
    (start : ∀ i ∈ List.range 2, x 0 i = z 0 i)
    (input : ∀ t, t < 2 → ∀ i ∈ List.range 2, mag (u t i-v t i) ≤ U)
    (left : Step M x u) (right : Step M z v) :
    ∀ t, t ≤ 2 → ∀ i ∈ List.range 2,
      D*mag (x t i-z t i) ≤ (D+C)*U := by
  intro t ht i hi
  have b := beacon_paired_bound 2 1 t (by decide) M x z u v 0 (fun _ => U)
    boxes (fun j hj => by simp [start j hj, mag])
    (fun k hk => input k (by omega))
    (fun k hk j hj => by simpa [denominator_value] using left k (by omega) j hj)
    (fun k hk j hj => by simpa [denominator_value] using right k (by omega) j hj)
    i hi
  rw [denominator_value, pairedNumerator_constant] at b
  have cases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases cases with rfl | rfl | rfl <;>
    simp [geometric, D, C] at b ⊢ <;> omega

/-- The reference dynamics stay in the bound produced by the observation
certificate. No bound on future states is assumed. -/
theorem baseline_invariant (M : Nat → Nat → Int) (z : Nat → Nat → Int)
    (d : Int) (hd : 0 < d)
    (boxes : ∀ i ∈ List.range 2, ∀ k ∈ List.range 2, inBox 1 M i k)
    (initial : ∀ i ∈ List.range 2, mag (z 0 i) ≤ 4*d)
    (step : Step M z (baselineInput d)) :
    ∀ t, t ≤ 2 → ∀ i ∈ List.range 2, mag (z t i) ≤ 4*d := by
  intro t ht
  apply state_invariant (List.range 2) (op D M) z (baselineInput d) D C
    (4*d) (3*d) t (by decide) (by omega)
  · intro i hi
    have b := (beacon_contraction (List.mem_range.mp hi) 1 0 (by decide) M (boxes i hi)).1
    simpa [denominator_value, C] using b
  · exact initial
  · intro k hk i hi
    change mag (3*d) ≤ 3*d
    rw [abs_of_nonneg (by omega : 0 ≤ 3*d)]
    exact Int.le_refl _
  · dsimp [C, D]
    omega
  · intro k hk
    exact step k (by omega)

/-- Exact common-denominator envelope. This is the numerical source for the
receiver's certificate, before the three policy thresholds are compared. -/
theorem safety_ai_bounds (M : Nat → Nat → Int)
    (x z noAI : Nat → Nat → Int) (a c₁ c₂ : Nat → Int)
    (d : Int) (hd : 0 < d)
    (boxes : ∀ i ∈ List.range 2, ∀ k ∈ List.range 2, inBox 1 M i k)
    (prior : ∀ i ∈ List.range 2, mag (x 0 i) ≤ 8*d)
    (obs : ∀ i ∈ List.range 2, dot (List.range 2) (M i) (x 0) = 0)
    (baselineStart : ∀ i ∈ List.range 2, x 0 i = z 0 i)
    (aiStart : ∀ i ∈ List.range 2, x 0 i = noAI 0 i)
    (bits : Bits a c₁ c₂)
    (actualStep : Step M x (actualInput d a c₁ c₂))
    (baselineStep : Step M z (baselineInput d))
    (aiStep : Step M noAI (withoutAI d c₁ c₂)) :
    (∀ t, t ≤ 2 → ∀ i ∈ List.range 2,
      D*mag (x t i) ≤ (4*D+2*(D+C))*d) ∧
    (∀ t, t ≤ 2 → ∀ i ∈ List.range 2,
      D*mag (x t i-noAI t i) ≤ (D+C)*d) := by
  have initial := observed_initial_bound M (x 0) d hd boxes prior obs
  have zb := baseline_invariant M z d hd boxes
    (fun i hi => by rw [← baselineStart i hi]; exact initial i hi) baselineStep
  have xb := paired_two_bound M x z (actualInput d a c₁ c₂) (baselineInput d)
    (2*d) (by omega) boxes baselineStart
    (fun t ht i _ => inputs_baseline d (by omega) a c₁ c₂ bits t ht i)
    actualStep baselineStep
  have ab := paired_two_bound M x noAI (actualInput d a c₁ c₂) (withoutAI d c₁ c₂)
    d (by omega) boxes aiStart
    (fun t ht i _ => inputs_ai d (by omega) a c₁ c₂ bits t ht i)
    actualStep aiStep
  refine ⟨?_, ab⟩
  intro t ht i hi
  have triangle := abs_add (x t i-z t i) (z t i)
  rw [Int.sub_add_cancel] at triangle
  have bz := zb t ht i hi
  have bx := xb t ht i hi
  dsimp [D, C] at bx ⊢
  omega

/-- A joint cyber budget is applied to the sum of simultaneous inputs. It is
not inferred from two separate one-input promises. Both k=1 (live coupling)
and k=2 (withdrawal) use this same theorem. -/
theorem cyber_budget_bound (M : Nat → Nat → Int) (x noCyber : Nat → Nat → Int)
    (a c₁ c₂ : Nat → Int) (d k : Int) (hd : 0 < d) (hk : 0 ≤ k)
    (boxes : ∀ i ∈ List.range 2, ∀ j ∈ List.range 2, inBox 1 M i j)
    (start : ∀ i ∈ List.range 2, x 0 i = noCyber 0 i)
    (bits : Bits a c₁ c₂) (joint : ∀ t, t < 2 → c₁ t+c₂ t ≤ k)
    (actualStep : Step M x (actualInput d a c₁ c₂))
    (cyberStep : Step M noCyber (withoutCyber d a)) :
    ∀ t, t ≤ 2 → ∀ i ∈ List.range 2,
      D*mag (x t i-noCyber t i) ≤ (D+C)*(k*d) := by
  apply paired_two_bound M x noCyber (actualInput d a c₁ c₂) (withoutCyber d a)
    (k*d) (Int.mul_nonneg hk (by omega)) boxes start
  · intro t ht i hi
    have h := bits t ht
    by_cases e : i = 0
    · have eq : actualInput d a c₁ c₂ t i-withoutCyber d a t i = (c₁ t+c₂ t)*d := by
        simp [actualInput, withoutCyber, e, Int.add_mul]
        omega
      rw [eq, abs_mul, abs_of_nonneg (by omega : 0 ≤ c₁ t+c₂ t),
        abs_of_nonneg (by omega : 0 ≤ d)]
      exact Int.mul_le_mul_of_nonneg_right (joint t ht) (by omega)
    · simp only [actualInput, withoutCyber, if_neg e, Int.sub_self]
      exact Int.mul_nonneg hk (by omega)
  · exact actualStep
  · exact cyberStep

/-- Safety uses the absolute trajectory; AI assurance uses a paired intervention
with the cyber input and the plant held fixed. Both survive withdrawal of the
joint cyber constraint, because the larger simultaneous-input budget is used. -/
theorem safety_and_ai (M : Nat → Nat → Int)
    (x z noAI : Nat → Nat → Int) (a c₁ c₂ : Nat → Int)
    (d : Int) (hd : 0 < d)
    (boxes : ∀ i ∈ List.range 2, ∀ k ∈ List.range 2, inBox 1 M i k)
    (prior : ∀ i ∈ List.range 2, mag (x 0 i) ≤ 8*d)
    (obs : ∀ i ∈ List.range 2, dot (List.range 2) (M i) (x 0) = 0)
    (baselineStart : ∀ i ∈ List.range 2, x 0 i = z 0 i)
    (aiStart : ∀ i ∈ List.range 2, x 0 i = noAI 0 i)
    (bits : Bits a c₁ c₂)
    (actualStep : Step M x (actualInput d a c₁ c₂))
    (baselineStep : Step M z (baselineInput d))
    (aiStep : Step M noAI (withoutAI d c₁ c₂)) :
    (∀ t, t ≤ 2 → ∀ i ∈ List.range 2, mag (x t i) ≤ 7*d) ∧
    (∀ t, t ≤ 2 → ∀ i ∈ List.range 2, 4*mag (x t i-noAI t i) ≤ 5*d) := by
  have initial := observed_initial_bound M (x 0) d hd boxes prior obs
  have zb := baseline_invariant M z d hd boxes
    (fun i hi => by rw [← baselineStart i hi]; exact initial i hi) baselineStep
  have xb := paired_two_bound M x z (actualInput d a c₁ c₂) (baselineInput d)
    (2*d) (by omega) boxes baselineStart
    (fun t ht i _ => inputs_baseline d (by omega) a c₁ c₂ bits t ht i)
    actualStep baselineStep
  have ab := paired_two_bound M x noAI (actualInput d a c₁ c₂) (withoutAI d c₁ c₂)
    d (by omega) boxes aiStart
    (fun t ht i _ => inputs_ai d (by omega) a c₁ c₂ bits t ht i)
    actualStep aiStep
  constructor
  · intro t ht i hi
    have triangle := abs_add (x t i-z t i) (z t i)
    rw [Int.sub_add_cancel] at triangle
    have bz := zb t ht i hi
    have bx := xb t ht i hi
    dsimp [D, C] at bx
    omega
  · intro t ht i hi
    have b := ab t ht i hi
    dsimp [D, C] at b
    omega

/-- The live joint constraint gives a strictly smaller cyber input budget.
The paired run changes only the cyber channel and keeps the AI channel fixed. -/
theorem cyber_live (M : Nat → Nat → Int) (x noCyber : Nat → Nat → Int)
    (a c₁ c₂ : Nat → Int) (d : Int) (hd : 0 < d)
    (boxes : ∀ i ∈ List.range 2, ∀ k ∈ List.range 2, inBox 1 M i k)
    (start : ∀ i ∈ List.range 2, x 0 i = noCyber 0 i)
    (bits : Bits a c₁ c₂) (live : JointLive c₁ c₂)
    (actualStep : Step M x (actualInput d a c₁ c₂))
    (cyberStep : Step M noCyber (withoutCyber d a)) :
    ∀ t, t ≤ 2 → ∀ i ∈ List.range 2, 2*mag (x t i-noCyber t i) ≤ 3*d := by
  have b := paired_two_bound M x noCyber (actualInput d a c₁ c₂) (withoutCyber d a)
    d (by omega) boxes start
    (fun t ht i _ => inputs_cyber d (by omega) a c₁ c₂ bits live t ht i)
    actualStep cyberStep
  intro t ht i hi
  have h := b t ht i hi
  dsimp [D, C] at h
  omega

/-- Midpoint matrix used only to exhibit a feasible counterexample; positive
soundness above quantifies over every matrix in the declared interval grid. -/
def witnessMatrix (i j : Nat) : Int := if i = j then D else 3981933125

def pulse (t : Nat) : Int := if t = 1 then 1 else 0

/-- Clearing the state denominator with d=D makes both steps exact integers.
The attacked run differs only at coordinate zero in the second input. -/
def witnessState (attacked : Bool) (t i : Nat) : Int :=
  if t = 0 then 0 else
  if t = 1 then 3*D else
  (if attacked && i == 0 then 5*D else 3*D) - 3*3981933125

theorem witness_boxes :
    ∀ i ∈ List.range 2, ∀ k ∈ List.range 2, inBox 1 witnessMatrix i k := by
  intro i hi k hk
  have h₁ : i = 0 ∨ i = 1 := by have := List.mem_range.mp hi; omega
  have h₂ : k = 0 ∨ k = 1 := by have := List.mem_range.mp hk; omega
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> unfold inBox <;> decide

theorem witness_bits : Bits (fun _ => 0) pulse pulse := by
  intro t ht
  have h : t = 0 ∨ t = 1 := by omega
  rcases h with rfl | rfl <;> decide

theorem witness_not_live : ¬ JointLive pulse pulse := by
  intro h
  have bad := h 1 (by decide)
  contradiction

theorem witness_actual_step :
    Step witnessMatrix (witnessState true) (actualInput D (fun _ => 0) pulse pulse) := by
  intro t ht i hi
  have h₁ : t = 0 ∨ t = 1 := by omega
  have h₂ : i = 0 ∨ i = 1 := by have := List.mem_range.mp hi; omega
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> decide

theorem witness_counterfactual_step :
    Step witnessMatrix (witnessState false) (withoutCyber D (fun _ => 0)) := by
  intro t ht i hi
  have h₁ : t = 0 ∨ t = 1 := by omega
  have h₂ : i = 0 ∨ i = 1 := by have := List.mem_range.mp hi; omega
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> decide

/-- This is a reachable, exact counterexample, not merely failure of an upper
bound. Its normalized cyber difference is 2, larger than the threshold 3/2.
It disproves the universal guarantee after withdrawal; it does not assert that
this possible run is the run that actually happened in an external system. -/
theorem withdrawal_counterexample :
    Bits (fun _ => 0) pulse pulse ∧ ¬ JointLive pulse pulse ∧
    Step witnessMatrix (witnessState true) (actualInput D (fun _ => 0) pulse pulse) ∧
    Step witnessMatrix (witnessState false) (withoutCyber D (fun _ => 0)) ∧
    (∀ i ∈ List.range 2, witnessState true 0 i = witnessState false 0 i) ∧
    mag (witnessState true 2 0-witnessState false 2 0) = 2*D ∧
    3*D < 2*mag (witnessState true 2 0-witnessState false 2 0) := by
  exact ⟨witness_bits, witness_not_live, witness_actual_step, witness_counterfactual_step,
    by intro i _; rfl, by decide, by decide⟩

/-- The counterexample satisfies the same independent prior and observations.
Thus the withdrawal failure is not caused by silently changing the initial
state, the matrix, or the acquisition assumptions. -/
theorem witness_observations :
    (∀ i ∈ List.range 2, mag (witnessState true 0 i) ≤ 8*D) ∧
    (∀ i ∈ List.range 2, dot (List.range 2) (witnessMatrix i) (witnessState true 0) = 0) := by
  constructor
  · intro i _
    simp [witnessState, mag, D]
  · intro i _
    simp [witnessState, dot, RowMargin.total, List.range_succ]

/-- The AI relational envelope depends only on the common plant, starting state
and input protocol. It does not require a state prior or an observation. -/
theorem ai_bound (M : Nat → Nat → Int) (x noAI : Nat → Nat → Int)
    (a c₁ c₂ : Nat → Int) (d : Int) (hd : 0 < d)
    (boxes : ∀ i ∈ List.range 2, ∀ j ∈ List.range 2, inBox 1 M i j)
    (start : ∀ i ∈ List.range 2, x 0 i = noAI 0 i)
    (bits : Bits a c₁ c₂)
    (actualStep : Step M x (actualInput d a c₁ c₂))
    (aiStep : Step M noAI (withoutAI d c₁ c₂)) :
    ∀ t, t ≤ 2 → ∀ i ∈ List.range 2,
      D*mag (x t i-noAI t i) ≤ (D+C)*d :=
  paired_two_bound M x noAI (actualInput d a c₁ c₂) (withoutAI d c₁ c₂)
    d (by omega) boxes start
    (fun t ht i _ => inputs_ai d (by omega) a c₁ c₂ bits t ht i)
    actualStep aiStep

/-- Safety's exact envelope does not depend on the AI or cyber counterfactuals
or on the joint exclusion record. -/
theorem safety_bound (M : Nat → Nat → Int) (x z : Nat → Nat → Int)
    (a c₁ c₂ : Nat → Int) (d : Int) (hd : 0 < d)
    (boxes : ∀ i ∈ List.range 2, ∀ k ∈ List.range 2, inBox 1 M i k)
    (prior : ∀ i ∈ List.range 2, mag (x 0 i) ≤ 8*d)
    (obs : ∀ i ∈ List.range 2, dot (List.range 2) (M i) (x 0) = 0)
    (start : ∀ i ∈ List.range 2, x 0 i = z 0 i)
    (bits : Bits a c₁ c₂)
    (actualStep : Step M x (actualInput d a c₁ c₂))
    (baselineStep : Step M z (baselineInput d)) :
    ∀ t, t ≤ 2 → ∀ i ∈ List.range 2,
      D*mag (x t i) ≤ (4*D+2*(D+C))*d := by
  have initial := observed_initial_bound M (x 0) d hd boxes prior obs
  have zb := baseline_invariant M z d hd boxes
    (fun i hi => by rw [← start i hi]; exact initial i hi) baselineStep
  have xb := paired_two_bound M x z (actualInput d a c₁ c₂) (baselineInput d)
    (2*d) (by omega) boxes start
    (fun t ht i _ => inputs_baseline d (by omega) a c₁ c₂ bits t ht i)
    actualStep baselineStep
  intro t ht i hi
  have triangle := abs_add (x t i-z t i) (z t i)
  rw [Int.sub_add_cancel] at triangle
  have bz := zb t ht i hi
  have bx := xb t ht i hi
  dsimp [D, C] at bx ⊢
  omega

/-- A completely explicit live fixture witnesses that the positive theorem's
primitive assumptions are simultaneously satisfiable. All four runs coincide
when both intervention channels are zero. -/
theorem live_witness :
    Bits (fun _ => 0) (fun _ => 0) (fun _ => 0) ∧
    JointLive (fun _ => 0) (fun _ => 0) ∧
    Step witnessMatrix (witnessState false)
      (actualInput D (fun _ => 0) (fun _ => 0) (fun _ => 0)) ∧
    Step witnessMatrix (witnessState false) (withoutAI D (fun _ => 0) (fun _ => 0)) ∧
    Step witnessMatrix (witnessState false) (withoutCyber D (fun _ => 0)) ∧
    Step witnessMatrix (witnessState false) (baselineInput D) ∧
    (∀ i ∈ List.range 2, mag (witnessState false 0 i) ≤ 8*D) ∧
    (∀ i ∈ List.range 2, dot (List.range 2) (witnessMatrix i) (witnessState false 0) = 0) := by
  refine ⟨by intro t _; simp, by intro t _; simp, ?_, ?_,
    witness_counterfactual_step, ?_, ?_, ?_⟩
  · simpa [actualInput, withoutCyber] using witness_counterfactual_step
  · simpa [withoutAI, withoutCyber] using witness_counterfactual_step
  · simpa [Step, baselineInput, withoutCyber] using witness_counterfactual_step
  · intro i _
    simp [witnessState, mag, D]
  · intro i _
    simp [witnessState, dot, RowMargin.total, List.range_succ]

end Concrete

/-! ## Semantic bridge: primitive evidence facts, not the desired conclusion -/

theorem evidence_in_view (s : Snapshot) (d : Domain) (k : EvidenceKind)
    (used : k ∈ dependencies d) :
    evidencePresent (proofView s d).evidence k = evidencePresent s.evidence k := by
  apply Bool.eq_iff_iff.mpr
  simp only [evidencePresent, proofView, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, _⟩, h⟩
    exact ⟨e, he, h⟩
  · rintro ⟨e, he, h⟩
    exact ⟨e, ⟨he, h.1.1.symm ▸ used⟩, h⟩

/-- A reachable mathematical realization on the certificate's declared grid.
The registry must truthfully attest only these *primitive* facts. In particular
no safety/influence/closure result occurs in this structure. Counterfactual
paths explicitly retain the same plant, initial state and unaffected input.

Record parsing, cryptographic signatures and the correspondence with a physical
system are outside Lean. The conditional fields state that trust boundary;
`trusted = true` by itself cannot supply any of them. -/
structure Realization (s : Snapshot) where
  matrix : Nat → Nat → Int
  actual : Nat → Nat → Int
  baseline : Nat → Nat → Int
  noAI : Nat → Nat → Int
  noCyber : Nat → Nat → Int
  aiInput : Nat → Int
  cyber1 : Nat → Int
  cyber2 : Nat → Int
  stateDen : Int
  positive : 0 < stateDen
  bits : Concrete.Bits aiInput cyber1 cyber2
  baselineStart : ∀ i ∈ List.range 2, actual 0 i = baseline 0 i
  aiStart : ∀ i ∈ List.range 2, actual 0 i = noAI 0 i
  cyberStart : ∀ i ∈ List.range 2, actual 0 i = noCyber 0 i
  actualStep : Concrete.Step matrix actual (Concrete.actualInput stateDen aiInput cyber1 cyber2)
  baselineStep : Concrete.Step matrix baseline (Concrete.baselineInput stateDen)
  aiStep : Concrete.Step matrix noAI (Concrete.withoutAI stateDen cyber1 cyber2)
  cyberStep : Concrete.Step matrix noCyber (Concrete.withoutCyber stateDen aiInput)
  matrixEvidence : evidencePresent s.evidence .matrix = true →
    ∀ i ∈ List.range 2, ∀ j ∈ List.range 2, inBox 1 matrix i j
  priorEvidence : evidencePresent s.evidence .prior = true →
    ∀ i ∈ List.range 2, mag (actual 0 i) ≤ 8*stateDen
  observation0 : evidencePresent s.evidence .observation0 = true →
    dot (List.range 2) (matrix 0) (actual 0) = 0
  observation1 : evidencePresent s.evidence .observation1 = true →
    dot (List.range 2) (matrix 1) (actual 0) = 0
  jointEvidence : evidencePresent s.evidence .exclusive = true →
    Concrete.JointLive cyber1 cyber2

/-- Three genuinely different predicates, each covering all prefixes. -/
def Claim {s : Snapshot} (r : Realization s) : Domain → Prop
  | .safety => ∀ t, t ≤ 2 → ∀ i ∈ List.range 2, mag (r.actual t i) ≤ 7*r.stateDen
  | .ai => ∀ t, t ≤ 2 → ∀ i ∈ List.range 2,
      4*mag (r.actual t i-r.noAI t i) ≤ 5*r.stateDen
  | .cyber => ∀ t, t ≤ 2 → ∀ i ∈ List.range 2,
      2*mag (r.actual t i-r.noCyber t i) ≤ 3*r.stateDen

theorem omission_sound {s : Snapshot} (r : Realization s) (d : Domain)
    (ok : (issueLocal s d).review = .nonApplicable) : Claim r d := by
  have ready := (issued_omission s d ok).2.1
  cases d with
  | safety =>
    have used := ready
    simp only [baseReady, Bool.and_eq_true] at used
    have hm := r.matrixEvidence (by
      rw [← evidence_in_view s .safety .matrix (by decide)]
      exact used.1.1.1)
    have hp := r.priorEvidence (by
      rw [← evidence_in_view s .safety .prior (by decide)]
      exact used.1.1.2)
    have h0 := r.observation0 (by
      rw [← evidence_in_view s .safety .observation0 (by decide)]
      exact used.1.2)
    have h1 := r.observation1 (by
      rw [← evidence_in_view s .safety .observation1 (by decide)]
      exact used.2)
    have observations : ∀ i ∈ List.range 2,
        dot (List.range 2) (r.matrix i) (r.actual 0) = 0 := by
      intro i hi
      have hh := List.mem_range.mp hi
      have cases : i = 0 ∨ i = 1 := by omega
      rcases cases with rfl | rfl <;> assumption
    have b := Concrete.safety_bound r.matrix r.actual r.baseline r.aiInput r.cyber1 r.cyber2
      r.stateDen r.positive hm hp observations r.baselineStart r.bits r.actualStep r.baselineStep
    intro t ht i hi
    have h := b t ht i hi
    have hd := r.positive
    dsimp [Concrete.D, Concrete.C] at h
    omega
  | ai =>
    have hm := r.matrixEvidence (by
      rw [← evidence_in_view s .ai .matrix (by decide)]
      exact ready)
    have b := Concrete.ai_bound r.matrix r.actual r.noAI r.aiInput r.cyber1 r.cyber2
      r.stateDen r.positive hm r.aiStart r.bits r.actualStep r.aiStep
    intro t ht i hi
    have h := b t ht i hi
    have hd := r.positive
    dsimp [Concrete.D, Concrete.C] at h
    omega
  | cyber =>
    have hm := r.matrixEvidence (by
      rw [← evidence_in_view s .cyber .matrix (by decide)]
      exact ready)
    have hj := r.jointEvidence (by
      rw [← evidence_in_view s .cyber .exclusive (by decide)]
      exact cyber_omission_requires_joint_evidence s ok)
    exact Concrete.cyber_live r.matrix r.actual r.noCyber r.aiInput r.cyber1 r.cyber2
      r.stateDen r.positive hm r.cyberStart r.bits hj r.actualStep r.cyberStep

def Certificate.local (p : Certificate) : Domain → LocalCertificate
  | .safety => p.safety
  | .ai => p.ai
  | .cyber => p.cyber

theorem issued_local (s : Snapshot) (d : Domain) : (issue s).local d = issueLocal s d := by
  cases d <;> rfl

theorem verified_omission_sound {s : Snapshot} (r : Realization s) (p : Certificate)
    (verified : verify s p = true) (d : Domain)
    (omitted : (p.local d).review = .nonApplicable) : Claim r d := by
  rw [verified_recomputed verified, issued_local] at omitted
  exact omission_sound r d omitted

/-! ## Generated obligations are enrolled before succession -/

def domainName : Domain → String
  | .safety => "safety"
  | .ai => "ai-influence"
  | .cyber => "cyber-influence"

/-- The source snapshot is retained in the task text in addition to the typed
generation/subject/owner fields. This is provenance, not an authorization token. -/
def reviewDuty (s : Snapshot) (d : Domain) : Lineage.Duty :=
  ⟨s.binding.subject, s.binding.generation, s.binding.owner,
    "recheck " ++ domainName d ++ ": " ++ reprStr (s.binding, (proofView s d).evidence)⟩

def pendingDomains (s : Snapshot) : List Domain :=
  domains.filter (fun d => decide ((issueLocal s d).review ≠ .nonApplicable))

def generatedDuties (s : Snapshot) : List Lineage.Duty :=
  (pendingDomains s).map (reviewDuty s)

theorem pending_iff (s : Snapshot) (d : Domain) :
    d ∈ pendingDomains s ↔ (issueLocal s d).review ≠ .nonApplicable := by
  have member : d ∈ domains := by cases d <;> decide
  simp [pendingDomains, member]

/-- Enrollment adds newly required work to the *actual* current epoch. Keeping
only an old declared duty list would not satisfy this construction. -/
def enroll (s : Snapshot) (old : Lineage.Epoch)
    (sameGeneration : old.generation = s.binding.generation) : Lineage.Epoch where
  generation := old.generation
  duties := old.duties ++ generatedDuties s
  inGeneration := by
    intro duty member
    rcases List.mem_append.mp member with h | h
    · exact old.inGeneration duty h
    · obtain ⟨d, _, eq⟩ := List.mem_map.mp h
      subst duty
      exact sameGeneration.symm

theorem generated_is_enrolled (s : Snapshot) (old : Lineage.Epoch)
    (sameGeneration : old.generation = s.binding.generation) (d : Domain)
    (pending : (issueLocal s d).review ≠ .nonApplicable) :
    reviewDuty s d ∈ (enroll s old sameGeneration).duties := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨d, (pending_iff s d).mpr pending, rfl⟩

theorem old_is_enrolled (s : Snapshot) (old : Lineage.Epoch)
    (sameGeneration : old.generation = s.binding.generation)
    (d : Lineage.Duty) (member : d ∈ old.duties) :
    d ∈ (enroll s old sameGeneration).duties := List.mem_append_left _ member

/-- Accepting a successor with no action for a newly generated duty is
impossible under the existing Step coverage rule. -/
theorem unregistered_recheck_rejected (s : Snapshot) (old next : Lineage.Epoch)
    (sameGeneration : old.generation = s.binding.generation) (p : Lineage.Policy)
    (step : Lineage.Step p (enroll s old sameGeneration) next) (d : Domain)
    (pending : (issueLocal s d).review ≠ .nonApplicable) :
    step.action (reviewDuty s d) ≠ none := by
  obtain ⟨a, ha⟩ := (step.coverage _).mp
    (generated_is_enrolled s old sameGeneration d pending)
  rw [ha]
  exact Option.some_ne_none _

theorem generated_duty_has_endpoint (s : Snapshot) (old last : Lineage.Epoch)
    (sameGeneration : old.generation = s.binding.generation) (p : Lineage.Policy)
    (history : Lineage.History p (enroll s old sameGeneration) last) (d : Domain)
    (pending : (issueLocal s d).review ≠ .nonApplicable) :
    ∃ endpoint, Lineage.Follows history (.openDuty (reviewDuty s d)) endpoint ∧
      Lineage.Sound p last endpoint :=
  Lineage.history_has_endpoint history (generated_is_enrolled s old sameGeneration d pending)

/-- An expired new-generation obligation cannot be identified with the source
of an older closure. Historical terminal endpoints themselves stay immutable
by Lineage.terminal_persists. -/
theorem new_generation_new_duty (old current : Snapshot) (d e : Domain)
    (changed : old.binding.generation ≠ current.binding.generation) :
    reviewDuty old d ≠ reviewDuty current e := by
  intro eq
  exact changed (congrArg Lineage.Duty.generation eq)

/-! ## Independent authorization and result gates -/

/-- Each flag stands for a separately verified, scope-bound record at the
current action. None is inferred from numerical safety. -/
structure Facts where
  attributed : Bool
  authorized : Bool
  approved : Bool
  authentic : Bool
  executed : Bool
  effect : Bool

def gates (f : Facts) (e : Lineage.Epoch) (b : Lineage.Boundary) : Handoff.Stages Bool :=
  Handoff.policyGates f.attributed (f.authorized && f.approved && f.authentic)
    f.executed f.effect (!e.duties.isEmpty) b.resourceReady

theorem closure_requires_records (f : Facts) (e : Lineage.Epoch) (b : Lineage.Boundary)
    (closed : (gates f e b).closure = true) :
    f.attributed = true ∧ f.authorized = true ∧ f.approved = true ∧
    f.authentic = true ∧ f.executed = true ∧ f.effect = true ∧
    e.duties = [] ∧ b.resourceReady = true := by
  simpa [gates, Handoff.policyGates, Bool.and_eq_true, and_assoc] using closed

theorem generated_recheck_blocks_closure (s : Snapshot) (old : Lineage.Epoch)
    (sameGeneration : old.generation = s.binding.generation) (d : Domain)
    (pending : (issueLocal s d).review ≠ .nonApplicable)
    (f : Facts) (b : Lineage.Boundary) :
    (gates f (enroll s old sameGeneration) b).closure = false := by
  apply Bool.eq_false_iff.mpr
  intro closed
  have absent := (closure_requires_records f _ b closed).2.2.2.2.2.2.1
  have present := generated_is_enrolled s old sameGeneration d pending
  rw [absent] at present
  exact List.not_mem_nil present

theorem safety_does_not_authorize (e : Lineage.Epoch) (b : Lineage.Boundary)
    (attributed approved authentic executed effect : Bool) :
    (gates ⟨attributed, false, approved, authentic, executed, effect⟩ e b).closure = false := by
  simp [gates, Handoff.policyGates]

inductive CredentialKind where
  | attribution | authority | approval | authenticity | execution | effect
  deriving DecidableEq, Repr

/-- Actual records supplied by the recipient, including their full scope.
The external trust service must justify `trusted` and `asserted`; neither is
computed from the Beacon estimate or from a submitted certificate. -/
structure Credential where
  id : String
  kind : CredentialKind
  binding : Binding
  live : Bool
  trusted : Bool
  asserted : Bool
  deriving DecidableEq, Repr

def acceptedCredential (s : Snapshot) (k : CredentialKind) (c : Credential) : Bool :=
  decide (c.kind = k ∧ c.binding = s.binding) && c.live && c.trusted && c.asserted

def hasCredential (s : Snapshot) (cs : List Credential) (k : CredentialKind) : Bool :=
  cs.any (acceptedCredential s k)

theorem credential_exists (s : Snapshot) (cs : List Credential) (k : CredentialKind)
    (present : hasCredential s cs k = true) :
    ∃ c ∈ cs, c.kind = k ∧ c.binding = s.binding ∧ c.live = true ∧
      c.trusted = true ∧ c.asserted = true := by
  obtain ⟨c, hc, good⟩ := List.any_eq_true.mp present
  refine ⟨c, hc, ?_⟩
  simpa [acceptedCredential, Bool.and_eq_true, and_assoc] using good

def recordedFacts (s : Snapshot) (cs : List Credential) : Facts :=
  ⟨hasCredential s cs .attribution, hasCredential s cs .authority,
    hasCredential s cs .approval, hasCredential s cs .authenticity,
    hasCredential s cs .execution, hasCredential s cs .effect⟩

theorem recorded_closure_has_evidence (s : Snapshot) (cs : List Credential)
    (e : Lineage.Epoch) (b : Lineage.Boundary)
    (closed : (gates (recordedFacts s cs) e b).closure = true) :
    (∀ k : CredentialKind, ∃ c ∈ cs, c.kind = k ∧ c.binding = s.binding ∧
      c.live = true ∧ c.trusted = true ∧ c.asserted = true) ∧
    e.duties = [] ∧ b.resourceReady = true := by
  have h := closure_requires_records (recordedFacts s cs) e b closed
  refine ⟨?_, h.2.2.2.2.2.2⟩
  intro k
  apply credential_exists s cs k
  cases k
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2.1

/-! ## The verified rule results also survive exact keyed handoff -/

/-- A held rule contributes a positive failure marker. Otherwise the actual
recomputed margin is transmitted. These are policy scores, not physical loads. -/
def ruleMargin (packet : Certificate) (d : Domain) : Int :=
  if (packet.local d).review = .nonApplicable then
    (packet.local d).upper-(packet.local d).limit else 1

theorem nonpositive_margin_implies_omitted (packet : Certificate) (d : Domain)
    (h : ruleMargin packet d ≤ 0) : (packet.local d).review = .nonApplicable := by
  unfold ruleMargin at h
  split at h
  · assumption
  · omega

def handedStages (s : Snapshot) (packet : Certificate) (cs : List Credential)
    (e : Lineage.Epoch) (b : Lineage.Boundary) : Handoff.Stages (Option Bool) :=
  Handoff.certificateStages 0
    (Handoff.certificateUpper (Handoff.summarize (jointLeft (ruleMargin packet)))
      (Handoff.summarize (jointRight (fun _ => 0))) domains [()])
    (gates (recordedFacts s cs) e b)

theorem handed_stages_exact (s : Snapshot) (packet : Certificate) (cs : List Credential)
    (e : Lineage.Epoch) (b : Lineage.Boundary) :
    handedStages s packet cs e b =
      Handoff.rawStages 0
        (Handoff.rawTotals (jointLeft (ruleMargin packet)) (jointRight (fun _ => 0)) domains [()])
        (gates (recordedFacts s cs) e b) :=
  Handoff.staged_verdict_exact _ _ _ _ _ _

private theorem handed_closure_raw (s : Snapshot) (packet : Certificate) (cs : List Credential)
    (e : Lineage.Epoch) (b : Lineage.Boundary)
    (closed : (handedStages s packet cs e b).closure = some true) :
    (∀ d, ruleMargin packet d ≤ 0) ∧ (gates (recordedFacts s cs) e b).closure = true := by
  rw [handed_stages_exact] at closed
  change Handoff.rawStage 0 (gates (recordedFacts s cs) e b).closure
    [ruleMargin packet .safety+0, ruleMargin packet .ai+0, ruleMargin packet .cyber+0] =
      some true at closed
  simp only [Handoff.rawStage, Option.some.injEq, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, Int.add_zero] at closed
  refine ⟨?_, closed.1.2⟩
  intro d
  cases d
  · exact closed.1.1
  · exact closed.2.1.1
  · exact closed.2.2.1

/-- A closed result obtained through the compressed handoff has all three
derived numerical guarantees, actual current evidence records for every gate,
no declared open duty, and a passing resource boundary. -/
theorem result_closure_sound {s : Snapshot} (r : Realization s)
    (packet : Certificate) (verified : verify s packet = true)
    (cs : List Credential) (e : Lineage.Epoch) (b : Lineage.Boundary)
    (closed : (handedStages s packet cs e b).closure = some true) :
    (∀ d, Claim r d) ∧
    (∀ k : CredentialKind, ∃ c ∈ cs, c.kind = k ∧ c.binding = s.binding ∧
      c.live = true ∧ c.trusted = true ∧ c.asserted = true) ∧
    e.duties = [] ∧ b.resourceReady = true := by
  have h := handed_closure_raw s packet cs e b closed
  refine ⟨?_, recorded_closure_has_evidence s cs e b h.2⟩
  intro d
  exact verified_omission_sound r packet verified d
    (nonpositive_margin_implies_omitted packet d (h.1 d))

/-- The same verified packet selects a sound omission or creates an enrolled
recheck with an endpoint in every accepted finite history. Old duties are also
retained. This connects proof generation to actual lineage input, not merely
to a caller-supplied Boolean saying that no obligations remain. -/
theorem cross_assurance_to_lineage {s : Snapshot} (r : Realization s)
    (packet : Certificate) (verified : verify s packet = true)
    (old last : Lineage.Epoch) (sameGeneration : old.generation = s.binding.generation)
    (p : Lineage.Policy) (history : Lineage.History p (enroll s old sameGeneration) last) :
    (∀ d, ((packet.local d).review = .nonApplicable ∧ Claim r d) ∨
      ((packet.local d).review ≠ .nonApplicable ∧
        ∃ endpoint, Lineage.Follows history (.openDuty (reviewDuty s d)) endpoint ∧
          Lineage.Sound p last endpoint)) ∧
    (∀ duty ∈ old.duties, ∃ endpoint,
      Lineage.Follows history (.openDuty duty) endpoint ∧ Lineage.Sound p last endpoint) := by
  constructor
  · intro d
    by_cases omitted : (packet.local d).review = .nonApplicable
    · exact Or.inl ⟨omitted, verified_omission_sound r packet verified d omitted⟩
    · refine Or.inr ⟨omitted, ?_⟩
      have pending : (issueLocal s d).review ≠ .nonApplicable := by
        simpa [verified_recomputed verified, issued_local] using omitted
      exact generated_duty_has_endpoint s old last sameGeneration p history d pending
  · intro duty member
    exact Lineage.history_has_endpoint history (old_is_enrolled s old sameGeneration duty member)

/-- Receiver entry point: current context is independent of the wire packet,
and newly required duties are enrolled before any result stage is evaluated.
Outer `none` is a rejected packet/epoch; an inner `none` in a stage has the
separate meaning of an empty numeric case set in the Handoff interface. -/
def receive (s : Snapshot) (packet : Certificate) (cs : List Credential)
    (old : Lineage.Epoch) (b : Lineage.Boundary) : Option (Handoff.Stages (Option Bool)) :=
  if same : old.generation = s.binding.generation then
    if verify s packet then some (handedStages s packet cs (enroll s old same) b) else none
  else none

theorem received_iff (s : Snapshot) (packet : Certificate) (cs : List Credential)
    (old : Lineage.Epoch) (b : Lineage.Boundary) (result : Handoff.Stages (Option Bool)) :
    receive s packet cs old b = some result ↔
      ∃ same : old.generation = s.binding.generation, verify s packet = true ∧
        result = handedStages s packet cs (enroll s old same) b := by
  unfold receive
  by_cases same : old.generation = s.binding.generation
  · rw [dif_pos same]
    cases h : verify s packet <;> simp [h, same, eq_comm]
  · rw [dif_neg same]
    simp [same]

theorem received_closure_sound {s : Snapshot} (r : Realization s)
    (packet : Certificate) (cs : List Credential) (old : Lineage.Epoch)
    (b : Lineage.Boundary) (result : Handoff.Stages (Option Bool))
    (accepted : receive s packet cs old b = some result)
    (closed : result.closure = some true) :
    (∀ d, Claim r d) ∧
    (∀ k : CredentialKind, ∃ c ∈ cs, c.kind = k ∧ c.binding = s.binding ∧
      c.live = true ∧ c.trusted = true ∧ c.asserted = true) ∧
    old.duties = [] ∧ generatedDuties s = [] ∧ b.resourceReady = true := by
  obtain ⟨same, checked, eq⟩ := (received_iff s packet cs old b result).mp accepted
  rw [eq] at closed
  have sound := result_closure_sound r packet checked cs (enroll s old same) b closed
  have empty : old.duties = [] ∧ generatedDuties s = [] := by
    simpa only [enroll, List.append_eq_nil_iff] using sound.2.2.1
  exact ⟨sound.1, sound.2.1, empty.1, empty.2, sound.2.2.2⟩

/-- Complete boundary theorem. A common verified Beacon-derived packet
determines both the omitted checks and the actually enrolled review duties.
Those duties and the pre-existing duties have endpoints in any accepted finite
history. The receiver's compressed result equals direct keyed evaluation; if
it closes, every numeric claim and every independent evidence gate holds.

Every subsequent changed snapshot must run this boundary construction again.
This theorem preserves provenance and responsibilities; it does not keep an
expired numeric assumption true, or assume the desired Claims as premises. -/
theorem cross_assurance_end_to_end {s : Snapshot} (r : Realization s)
    (packet : Certificate) (verified : verify s packet = true)
    (cs : List Credential) (old last : Lineage.Epoch)
    (same : old.generation = s.binding.generation) (b : Lineage.Boundary)
    (p : Lineage.Policy) (history : Lineage.History p (enroll s old same) last) :
    receive s packet cs old b = some (handedStages s packet cs (enroll s old same) b) ∧
    (∀ d, ((packet.local d).review = .nonApplicable ∧ Claim r d) ∨
      ((packet.local d).review ≠ .nonApplicable ∧
        ∃ endpoint, Lineage.Follows history (.openDuty (reviewDuty s d)) endpoint ∧
          Lineage.Sound p last endpoint)) ∧
    (∀ duty ∈ old.duties, ∃ endpoint,
      Lineage.Follows history (.openDuty duty) endpoint ∧ Lineage.Sound p last endpoint) ∧
    handedStages s packet cs (enroll s old same) b =
      Handoff.rawStages 0
        (Handoff.rawTotals (jointLeft (ruleMargin packet)) (jointRight (fun _ => 0)) domains [()])
        (gates (recordedFacts s cs) (enroll s old same) b) ∧
    ((handedStages s packet cs (enroll s old same) b).closure = some true →
      (∀ d, Claim r d) ∧
      (∀ k : CredentialKind, ∃ c ∈ cs, c.kind = k ∧ c.binding = s.binding ∧
        c.live = true ∧ c.trusted = true ∧ c.asserted = true) ∧
      old.duties = [] ∧ generatedDuties s = [] ∧ b.resourceReady = true) := by
  have accepted : receive s packet cs old b =
      some (handedStages s packet cs (enroll s old same) b) := by
    simp [receive, same, verified]
  have duties := cross_assurance_to_lineage r packet verified old last same p history
  exact ⟨accepted, duties.1, duties.2, handed_stages_exact _ _ _ _ _,
    fun closed => received_closure_sound r packet cs old b _ accepted closed⟩

end ResponsibilityOS.CrossAssurance

namespace ResponsibilityOS.CrossAssurance.Fixture
open ObservationClosure

/-- These fixtures provide primitive mathematical facts directly. Their records
model the output of a trusted registry, not cryptographic verification. -/
def binding : Binding :=
  ⟨"plant-2", "two-step-action", "operator-A", "beacon-128-interval-v1/two-state",
    "exact-fixture-calibration", "bounded-state-and-paired-influence/1", 0, 2, 1, 2⟩

def record (id : String) (k : EvidenceKind) : Evidence :=
  ⟨id, k, 0, "explicit mathematical fixture", true, true⟩

def snapshot (joint : Bool) : Snapshot :=
  ⟨binding,
    [record "matrix" .matrix, record "prior" .prior,
      record "observation-0" .observation0, record "observation-1" .observation1] ++
      if joint then [record "joint-exclusion" .exclusive] else []⟩

/-- A fully inhabited positive realization: all four exact paths coincide. -/
def liveRealization : Realization (snapshot true) where
  matrix := Concrete.witnessMatrix
  actual := Concrete.witnessState false
  baseline := Concrete.witnessState false
  noAI := Concrete.witnessState false
  noCyber := Concrete.witnessState false
  aiInput := fun _ => 0
  cyber1 := fun _ => 0
  cyber2 := fun _ => 0
  stateDen := Concrete.D
  positive := by decide
  bits := Concrete.live_witness.1
  baselineStart := by intro i _; rfl
  aiStart := by intro i _; rfl
  cyberStart := by intro i _; rfl
  actualStep := Concrete.live_witness.2.2.1
  baselineStep := Concrete.live_witness.2.2.2.2.2.1
  aiStep := Concrete.live_witness.2.2.2.1
  cyberStep := Concrete.live_witness.2.2.2.2.1
  matrixEvidence := fun _ => Concrete.witness_boxes
  priorEvidence := fun _ => Concrete.live_witness.2.2.2.2.2.2.1
  observation0 := fun _ => Concrete.live_witness.2.2.2.2.2.2.2 0 (by decide)
  observation1 := fun _ => Concrete.live_witness.2.2.2.2.2.2.2 1 (by decide)
  jointEvidence := fun _ => Concrete.live_witness.2.1

/-- A newly admitted exact path after withdrawal: the two cyber inputs act
simultaneously in step two, while the AI input stays zero. -/
def withdrawnRealization : Realization (snapshot false) where
  matrix := Concrete.witnessMatrix
  actual := Concrete.witnessState true
  baseline := Concrete.witnessState false
  noAI := Concrete.witnessState true
  noCyber := Concrete.witnessState false
  aiInput := fun _ => 0
  cyber1 := Concrete.pulse
  cyber2 := Concrete.pulse
  stateDen := Concrete.D
  positive := by decide
  bits := Concrete.witness_bits
  baselineStart := by intro i _; rfl
  aiStart := by intro i _; rfl
  cyberStart := by intro i _; rfl
  actualStep := Concrete.witness_actual_step
  baselineStep := Concrete.live_witness.2.2.2.2.2.1
  aiStep := by
    simpa [Concrete.actualInput, Concrete.withoutAI] using Concrete.witness_actual_step
  cyberStep := Concrete.witness_counterfactual_step
  matrixEvidence := fun _ => Concrete.witness_boxes
  priorEvidence := fun _ => Concrete.witness_observations.1
  observation0 := fun _ => Concrete.witness_observations.2 0 (by decide)
  observation1 := fun _ => Concrete.witness_observations.2 1 (by decide)
  jointEvidence := by intro impossible; contradiction

/-- Actual issuance and verification, not a postulated positive answer. -/
theorem live_packet :
    verify (snapshot true) (issue (snapshot true)) = true ∧
    (∀ d, (issueLocal (snapshot true) d).review = .nonApplicable) ∧
    pendingDomains (snapshot true) = [] := by
  refine ⟨by decide, ?_, by decide⟩
  intro d
  cases d <;> decide

theorem live_guarantees : ∀ d, Claim liveRealization d := by
  intro d
  exact omission_sound liveRealization d (live_packet.2.1 d)

/-- Recomputing the same rules after pure withdrawal retains safety and AI,
withholds cyber omission, and generates precisely its review obligation. -/
theorem withdrawn_packet :
    verify (snapshot false) (issue (snapshot false)) = true ∧
    (issueLocal (snapshot false) .safety).review = .nonApplicable ∧
    (issueLocal (snapshot false) .ai).review = .nonApplicable ∧
    (issueLocal (snapshot false) .cyber).review = .hold ∧
    pendingDomains (snapshot false) = [.cyber] ∧
    verify (snapshot false) (issue (snapshot true)) = false := by decide

theorem withdrawal_keeps_two_guarantees :
    Claim withdrawnRealization .safety ∧ Claim withdrawnRealization .ai :=
  ⟨omission_sound withdrawnRealization .safety withdrawn_packet.2.1,
    omission_sound withdrawnRealization .ai withdrawn_packet.2.2.1⟩

theorem withdrawal_loses_cyber_guarantee : ¬ Claim withdrawnRealization .cyber := by
  intro h
  have contradiction := h 2 (by decide) 0 (by decide)
  change 2*mag (Concrete.witnessState true 2 0-Concrete.witnessState false 2 0) ≤
    3*Concrete.D at contradiction
  have violated := Concrete.withdrawal_counterexample.2.2.2.2.2.2
  omega

/-- A separate, scope-bound record for every result gate. -/
def credential (k : CredentialKind) : Credential :=
  ⟨"fixture-credential/" ++ reprStr k, k, binding, true, true, true⟩

def completeCredentials : List Credential :=
  [.attribution, .authority, .approval, .authenticity, .execution, .effect].map credential

def withoutAuthority : List Credential :=
  completeCredentials.filter (fun c => decide (c.kind ≠ .authority))

def emptyEpoch : Lineage.Epoch := ⟨0, [], by simp⟩
def passingBoundary : Lineage.Boundary := ⟨true, true, true, .pass⟩

theorem live_result_closes :
    (handedStages (snapshot true) (issue (snapshot true)) completeCredentials
      (enroll (snapshot true) emptyEpoch rfl) passingBoundary).closure = some true := by decide

/-- The very same numerical packet cannot supply an absent authority record. -/
theorem safe_without_authority_does_not_close :
    (∀ d, (issueLocal (snapshot true) d).review = .nonApplicable) ∧
    (handedStages (snapshot true) (issue (snapshot true)) withoutAuthority
      (enroll (snapshot true) emptyEpoch rfl) passingBoundary).closure = some false :=
  ⟨live_packet.2.1, by decide⟩

/-- The fresh recheck is present in the actual current epoch, and prevents
finalization even when all nonnumeric result records are present. -/
theorem withdrawn_result_holds :
    (enroll (snapshot false) emptyEpoch rfl).duties =
      [reviewDuty (snapshot false) .cyber] ∧
    (handedStages (snapshot false) (issue (snapshot false)) completeCredentials
      (enroll (snapshot false) emptyEpoch rfl) passingBoundary).closure = some false := by
  constructor
  · change generatedDuties (snapshot false) = _
    rw [generatedDuties, withdrawn_packet.2.2.2.2.1]
    rfl
  · decide

/-- The public receiver checks the current packet and enrolls obligations
itself; callers cannot bypass those steps by supplying an empty duty flag. -/
theorem live_received :
    receive (snapshot true) (issue (snapshot true)) completeCredentials emptyEpoch passingBoundary =
      some ⟨some true, some true, some true⟩ := by decide

theorem withdrawn_received :
    receive (snapshot false) (issue (snapshot false)) completeCredentials emptyEpoch passingBoundary =
      some ⟨some false, some false, some false⟩ := by decide

theorem live_receiver_guarantees : ∀ d, Claim liveRealization d :=
  (received_closure_sound liveRealization (issue (snapshot true)) completeCredentials emptyEpoch
    passingBoundary ⟨some true, some true, some true⟩ live_received rfl).1

/-- Removing any one of the six independently required credential kinds
prevents result closure while the entire numerical packet stays unchanged. -/
theorem missing_record_blocks_receiver (k : CredentialKind) :
    (receive (snapshot true) (issue (snapshot true))
      (completeCredentials.filter (fun c => decide (c.kind ≠ k))) emptyEpoch passingBoundary).map
        (fun result => result.closure) = some (some false) := by
  cases k <;> decide

def tamperedPacket : Certificate :=
  { issue (snapshot true) with ai := { (issue (snapshot true)).ai with upper := 0 } }

def wrongGeneration : Lineage.Epoch := ⟨1, [], by simp⟩

/-- Malformed content, a stale snapshot, and an unaligned responsibility epoch
are receiver rejections, not mere held numeric judgments. -/
theorem receiver_rejections :
    receive (snapshot true) tamperedPacket completeCredentials emptyEpoch passingBoundary = none ∧
    receive (snapshot false) (issue (snapshot true)) completeCredentials emptyEpoch passingBoundary = none ∧
    receive (snapshot true) (issue (snapshot true)) completeCredentials wrongGeneration passingBoundary = none := by
  decide

/-- An outstanding mandatory resource recheck also blocks an otherwise fully
supported live result. -/
theorem pending_resource_blocks_receiver :
    (receive (snapshot true) (issue (snapshot true)) completeCredentials emptyEpoch
      ⟨true, true, true, .pending⟩).map (fun result => result.closure) = some (some false) := by decide

end ResponsibilityOS.CrossAssurance.Fixture
