import ResponsibilityOS.CrossAssurance
import ResponsibilityOS.EvidenceDecoding

/-!
# Assurance under accumulated and withdrawn evidence

All numerical values below are integers on one declared common positive scale.
An unchanged judgment origin does not identify the current measurement, model,
rule, units, actor or generation.  Those bindings are checked by the receiver.
The interval and directional results are conditional on the actual observation
and influence assumptions, not on a chosen name for an origin.
-/

namespace ResponsibilityOS.AssuranceEvolution

structure Interval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

def Interval.Contains (i : Interval) (x : Int) : Prop := i.lo ≤ x ∧ x ≤ i.hi

/-- An empty/uncertified model, stale binding, or inverted interval is not an
ordinary numerical judgment.  `inhabited` must be certified by the producer;
the integration below obtains it from an explicit realized finite world. -/
def checkedReview (current inhabited : Bool) (i : Interval) (threshold : Int) :
    Option BeaconEvidence.Review :=
  if current && inhabited && decide (i.lo ≤ i.hi) then
    some (BeaconEvidence.classify i.lo i.hi threshold)
  else none

theorem checkedReview_sound (current inhabited : Bool) (i : Interval)
    (threshold x : Int) (hx : i.Contains x) :
    (checkedReview current inhabited i threshold = some .nonApplicable → x ≤ threshold) ∧
    (checkedReview current inhabited i threshold = some .required → threshold < x) := by
  have h := BeaconEvidence.decision_sound i.lo i.hi threshold x hx.1 hx.2
  unfold checkedReview
  split
  · simpa only [Option.some.injEq] using h
  · simp

theorem checkedReview_rejects (current inhabited : Bool) (i : Interval) (threshold : Int)
    (h : current = false ∨ inhabited = false ∨ i.hi < i.lo) :
    checkedReview current inhabited i threshold = none := by
  rcases h with h | h | h
  · simp [checkedReview, h]
  · simp [checkedReview, h]
  · have hn : ¬ i.lo ≤ i.hi := by omega
    simp [checkedReview, hn]

theorem interval_contains_ordered (i : Interval) (x : Int) (hx : i.Contains x) :
    i.lo ≤ i.hi := by exact Int.le_trans hx.1 hx.2

/-- Certification of a fixed quantity grows in both directions when its bounds
tighten.  No such conclusion is made after withdrawal or a change of meaning. -/
theorem two_sided_refinement (old new : Interval) (threshold : Int)
    (hl : old.lo ≤ new.lo) (hu : new.hi ≤ old.hi)
    (hn : new.lo ≤ new.hi) :
    (BeaconEvidence.classify old.lo old.hi threshold = .nonApplicable →
      BeaconEvidence.classify new.lo new.hi threshold = .nonApplicable) ∧
    (BeaconEvidence.classify old.lo old.hi threshold = .required →
      BeaconEvidence.classify new.lo new.hi threshold = .required) := by
  have ho : old.lo ≤ old.hi := by omega
  constructor
  · intro h
    have bound := (BeaconEvidence.decision_sound old.lo old.hi threshold old.hi
      ho (Int.le_refl _)).1 h
    have hnew : new.hi ≤ threshold := by omega
    simp [BeaconEvidence.classify, hnew]
  · intro h
    have bound := (BeaconEvidence.decision_sound old.lo old.hi threshold old.lo
      (Int.le_refl _) ho).2 h
    have hnew : threshold < new.lo := by omega
    have hnhi : ¬ new.hi ≤ threshold := by omega
    simp [BeaconEvidence.classify, hnhi, hnew]

theorem compatible_decisions_disjoint (i : Interval) (threshold x : Int)
    (hx : i.Contains x) : ¬ (i.hi ≤ threshold ∧ threshold < i.lo) := by
  intro h
  have := hx.1
  have := hx.2
  omega

/-- The smallest signed interval justified by asymmetric change allowances. -/
def widen (i : Interval) (minus plus : Int) : Interval :=
  ⟨i.lo - minus, i.hi + plus⟩

theorem widen_sound (i : Interval) (old new minus plus : Int)
    (hi : i.Contains old) (hc : -minus ≤ new - old ∧ new - old ≤ plus) :
    (widen i minus plus).Contains new := by
  simp only [Interval.Contains, widen]
  have := hi.1
  have := hi.2
  omega

def intersect (a b : Interval) : Interval := ⟨max a.lo b.lo, min a.hi b.hi⟩

theorem intersect_sound (a b : Interval) (x : Int)
    (ha : a.Contains x) (hb : b.Contains x) : (intersect a b).Contains x := by
  simp only [Interval.Contains, intersect]
  have := ha.1
  have := ha.2
  have := hb.1
  have := hb.2
  omega

/-- A directed pseudometric: zero separation need not imply equal actions. -/
structure Directional (α : Type) where
  dist : α → α → Int
  nonnegative : ∀ x y, 0 ≤ dist x y
  self : ∀ x, dist x x = 0
  triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

structure Sample (α : Type) where
  point : α
  lo : Int
  hi : Int

def lowerTerm (d : Directional α) (i : Sample α) (x : α) := i.lo - d.dist x i.point
def upperTerm (d : Directional α) (i : Sample α) (x : α) := i.hi + d.dist i.point x

/-- Seeded finite extrema.  The seed is an actual observation, so no sentinel
can accidentally turn the empty observation set into a valid bound. -/
def maxFold (seed : Int) (xs : List β) (f : β → Int) : Int :=
  match xs with
  | [] => seed
  | x :: rest => max (f x) (maxFold seed rest f)

theorem le_maxFold_seed (seed : Int) (xs : List β) (f : β → Int) :
    seed ≤ maxFold seed xs f := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih => simp only [maxFold]; omega

theorem le_maxFold_member (seed : Int) (xs : List β) (f : β → Int)
    (x : β) (hx : x ∈ xs) : f x ≤ maxFold seed xs f := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    simp only [List.mem_cons] at hx
    simp only [maxFold]
    rcases hx with rfl | hx
    · omega
    · have := ih hx; omega

theorem maxFold_le (seed : Int) (xs : List β) (f : β → Int) (b : Int)
    (hs : seed ≤ b) (hx : ∀ x ∈ xs, f x ≤ b) : maxFold seed xs f ≤ b := by
  induction xs with
  | nil => exact hs
  | cons x xs ih =>
    have hh := hx x (by simp)
    have ht := ih (fun y hy => hx y (by simp [hy]))
    simp only [maxFold]
    omega

theorem maxFold_attained (head : β) (tail : List β) (f : β → Int) :
    ∃ x ∈ head :: tail, maxFold (f head) tail f = f x := by
  induction tail with
  | nil => exact ⟨head, by simp, rfl⟩
  | cons a tail ih =>
    rcases ih with ⟨x, hx, he⟩
    by_cases h : f a ≤ maxFold (f head) tail f
    · refine ⟨x, ?_, ?_⟩
      · simp only [List.mem_cons] at hx ⊢
        rcases hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr (Or.inr hx)
      · simp only [maxFold]; omega
    · exact ⟨a, by simp, by simp only [maxFold]; omega⟩

def envelope (d : Directional α) (head : Sample α) (tail : List (Sample α))
    (x : α) : Interval :=
  ⟨maxFold (lowerTerm d head x) tail (fun i => lowerTerm d i x),
   -maxFold (-upperTerm d head x) tail (fun i => -upperTerm d i x)⟩

def SamplesFit (head : Sample α) (tail : List (Sample α)) (g : α → Int) : Prop :=
  ∀ i ∈ head :: tail, i.lo ≤ g i.point ∧ g i.point ≤ i.hi

def Influenced (d : Directional α) (g : α → Int) : Prop :=
  ∀ x y, g y - g x ≤ d.dist x y

def SamplesConsistent (d : Directional α) (head : Sample α)
    (tail : List (Sample α)) : Prop :=
  ∀ i ∈ head :: tail, ∀ j ∈ head :: tail, i.lo ≤ j.hi + d.dist j.point i.point

theorem lowerTerm_le_envelope (d : Directional α) (head : Sample α)
    (tail : List (Sample α)) (x : α) (i : Sample α) (hi : i ∈ head :: tail) :
    lowerTerm d i x ≤ (envelope d head tail x).lo := by
  simp only [List.mem_cons] at hi
  rcases hi with rfl | hi
  · exact le_maxFold_seed _ _ _
  · exact le_maxFold_member _ _ _ _ hi

theorem envelope_le_upperTerm (d : Directional α) (head : Sample α)
    (tail : List (Sample α)) (x : α) (i : Sample α) (hi : i ∈ head :: tail) :
    (envelope d head tail x).hi ≤ upperTerm d i x := by
  have h : -upperTerm d i x ≤
      maxFold (-upperTerm d head x) tail (fun i => -upperTerm d i x) := by
    simp only [List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact le_maxFold_seed _ _ _
    · exact le_maxFold_member _ _ _ _ hi
  simp only [envelope]
  omega

theorem lower_envelope_le (d : Directional α) (head : Sample α)
    (tail : List (Sample α)) (x : α) (b : Int)
    (h : ∀ i ∈ head :: tail, lowerTerm d i x ≤ b) :
    (envelope d head tail x).lo ≤ b := by
  exact maxFold_le _ _ _ _ (h head (by simp)) (fun i hi => h i (by simp [hi]))

theorem le_upper_envelope (d : Directional α) (head : Sample α)
    (tail : List (Sample α)) (x : α) (b : Int)
    (h : ∀ i ∈ head :: tail, b ≤ upperTerm d i x) :
    b ≤ (envelope d head tail x).hi := by
  have hb : maxFold (-upperTerm d head x) tail (fun i => -upperTerm d i x) ≤ -b := by
    apply maxFold_le
    · have := h head (by simp); omega
    · intro i hi; have := h i (by simp [hi]); omega
  simp only [envelope]
  omega

theorem envelope_sound (d : Directional α) (head : Sample α)
    (tail : List (Sample α)) (g : α → Int)
    (fits : SamplesFit head tail g) (influence : Influenced d g) (x : α) :
    (envelope d head tail x).Contains (g x) := by
  constructor
  · apply lower_envelope_le
    intro i hi
    have hf := fits i hi
    have hd := influence x i.point
    simp only [lowerTerm]; omega
  · apply le_upper_envelope
    intro i hi
    have hf := fits i hi
    have hd := influence i.point x
    simp only [upperTerm]; omega

theorem fits_implies_consistent (d : Directional α) (head : Sample α)
    (tail : List (Sample α)) (g : α → Int)
    (fits : SamplesFit head tail g) (influence : Influenced d g) :
    SamplesConsistent d head tail := by
  intro i hi j hj
  have fi := fits i hi
  have fj := fits j hj
  have hd := influence j.point i.point
  omega

theorem envelope_ordered (d : Directional α) (head : Sample α)
    (tail : List (Sample α)) (consistent : SamplesConsistent d head tail) (x : α) :
    (envelope d head tail x).lo ≤ (envelope d head tail x).hi := by
  apply lower_envelope_le
  intro i hi
  apply le_upper_envelope
  intro j hj
  have hc := consistent i hi j hj
  have ht := d.triangle j.point x i.point
  simp only [lowerTerm, upperTerm]
  omega

theorem lower_envelope_influenced (d : Directional α) (head : Sample α)
    (tail : List (Sample α)) : Influenced d (fun x => (envelope d head tail x).lo) := by
  intro x y
  change (envelope d head tail y).lo - (envelope d head tail x).lo ≤ d.dist x y
  have h : (envelope d head tail y).lo ≤
      (envelope d head tail x).lo + d.dist x y := by
    apply lower_envelope_le
    intro i hi
    have hmax := lowerTerm_le_envelope d head tail x i hi
    have ht := d.triangle x y i.point
    simp only [lowerTerm] at hmax ⊢
    omega
  omega

theorem upper_envelope_influenced (d : Directional α) (head : Sample α)
    (tail : List (Sample α)) : Influenced d (fun x => (envelope d head tail x).hi) := by
  intro x y
  change (envelope d head tail y).hi - (envelope d head tail x).hi ≤ d.dist x y
  have h : (envelope d head tail y).hi - d.dist x y ≤
      (envelope d head tail x).hi := by
    apply le_upper_envelope
    intro i hi
    have hmin := envelope_le_upperTerm d head tail y i hi
    have ht := d.triangle i.point x y
    simp only [upperTerm] at hmin ⊢
    omega
  omega

theorem lower_envelope_fits (d : Directional α) (head : Sample α)
    (tail : List (Sample α)) (consistent : SamplesConsistent d head tail) :
    SamplesFit head tail (fun x => (envelope d head tail x).lo) := by
  intro i hi
  constructor
  · have h := lowerTerm_le_envelope d head tail i.point i hi
    simpa only [lowerTerm, d.self, Int.sub_zero] using h
  · apply lower_envelope_le
    intro j hj
    have h := consistent j hj i hi
    simp only [lowerTerm]
    omega

theorem upper_envelope_fits (d : Directional α) (head : Sample α)
    (tail : List (Sample α)) (consistent : SamplesConsistent d head tail) :
    SamplesFit head tail (fun x => (envelope d head tail x).hi) := by
  intro i hi
  constructor
  · apply le_upper_envelope
    intro j hj
    exact consistent i hi j hj
  · have h := envelope_le_upperTerm d head tail i.point i hi
    simpa only [upperTerm, d.self, Int.add_zero] using h

/-- Both endpoints are attained within the declared directed-influence function
class.  Physical models may form a stricter class, so this is not a completeness
claim for every concrete plant or every correlated multi-output model. -/
theorem envelope_extremal (d : Directional α) (head : Sample α)
    (tail : List (Sample α)) (consistent : SamplesConsistent d head tail) (x : α) :
    (∃ g, SamplesFit head tail g ∧ Influenced d g ∧ g x = (envelope d head tail x).lo) ∧
    (∃ g, SamplesFit head tail g ∧ Influenced d g ∧ g x = (envelope d head tail x).hi) := by
  exact ⟨⟨_, lower_envelope_fits d head tail consistent,
      lower_envelope_influenced d head tail, rfl⟩,
    ⟨_, upper_envelope_fits d head tail consistent,
      upper_envelope_influenced d head tail, rfl⟩⟩

theorem envelope_refines (d : Directional α) (head newHead : Sample α)
    (tail newTail : List (Sample α))
    (included : ∀ i ∈ head :: tail, i ∈ newHead :: newTail) (x : α) :
    (envelope d head tail x).lo ≤ (envelope d newHead newTail x).lo ∧
    (envelope d newHead newTail x).hi ≤ (envelope d head tail x).hi := by
  constructor
  · apply lower_envelope_le
    intro i hi
    exact lowerTerm_le_envelope d newHead newTail x i (included i hi)
  · apply le_upper_envelope
    intro i hi
    exact envelope_le_upperTerm d newHead newTail x i (included i hi)

theorem envelope_two_sided_growth (d : Directional α) (head newHead : Sample α)
    (tail newTail : List (Sample α))
    (included : ∀ i ∈ head :: tail, i ∈ newHead :: newTail)
    (consistent : SamplesConsistent d newHead newTail) (x : α) (threshold : Int) :
    (BeaconEvidence.classify (envelope d head tail x).lo (envelope d head tail x).hi threshold =
      .nonApplicable → BeaconEvidence.classify (envelope d newHead newTail x).lo
        (envelope d newHead newTail x).hi threshold = .nonApplicable) ∧
    (BeaconEvidence.classify (envelope d head tail x).lo (envelope d head tail x).hi threshold =
      .required → BeaconEvidence.classify (envelope d newHead newTail x).lo
        (envelope d newHead newTail x).hi threshold = .required) := by
  have hr := envelope_refines d head newHead tail newTail included x
  exact two_sided_refinement _ _ threshold hr.1 hr.2
    (envelope_ordered d newHead newTail consistent x)


/-- The positive part is retained separately for each direction. -/
def positivePart (a : Int) := max a 0

theorem signed_increment_bound (c h delta : Int) (hh : 0 ≤ h) (hd : h ≤ delta) :
    -positivePart (-c) * delta ≤ c * h ∧ c * h ≤ positivePart c * delta := by
  by_cases hc : 0 ≤ c
  · have h0 := Int.mul_nonneg hc hh
    have hu := Int.mul_le_mul_of_nonneg_left hd hc
    have hp : positivePart c = c := by simp only [positivePart]; omega
    have hn : positivePart (-c) = 0 := by simp only [positivePart]; omega
    simp only [hp, hn, Int.neg_zero, Int.zero_mul]
    exact ⟨h0, hu⟩
  · have hn : 0 ≤ -c := by omega
    have h0 := Int.mul_nonneg hn hh
    have hl := Int.mul_le_mul_of_nonneg_left hd hn
    have hp : positivePart c = 0 := by simp only [positivePart]; omega
    have hm : positivePart (-c) = -c := by simp only [positivePart]; omega
    simp only [Int.neg_mul] at h0 hl
    simp only [hp, hm, Int.neg_neg, Int.zero_mul]
    omega

/-- For a time-sharing group the coefficient is summed before this theorem is
applied.  Applying it to independent per-time responses gives the wider bound. -/
theorem signed_group_bound (is : List ι) (coeff response : ι → Int) (delta : Int)
    (h : ∀ i ∈ is, 0 ≤ response i ∧ response i ≤ delta) :
    -RowMargin.total is (fun i => positivePart (-coeff i) * delta) ≤
      RowMargin.total is (fun i => coeff i * response i) ∧
    RowMargin.total is (fun i => coeff i * response i) ≤
      RowMargin.total is (fun i => positivePart (coeff i) * delta) := by
  induction is with
  | nil => simp [RowMargin.total]
  | cons i rest ih =>
    have hh := h i (by simp)
    have hi := signed_increment_bound (coeff i) (response i) delta hh.1 hh.2
    simp only [Int.neg_mul] at hi
    have ht := ih (fun j hj => h j (by simp [hj]))
    simp only [RowMargin.total]
    omega

theorem shared_response_identity (a b response : Int) :
    (a + b) * response = a * response + b * response := Int.add_mul _ _ _

theorem shared_positive_bound (a b delta : Int) (hd : 0 ≤ delta) :
    positivePart (a + b) * delta ≤ (positivePart a + positivePart b) * delta := by
  apply Int.mul_le_mul_of_nonneg_right _ hd
  simp only [positivePart]
  omega

def oneDist (plus minus x y : Int) :=
  plus * positivePart (y - x) + minus * positivePart (x - y)

theorem oneDist_nonnegative (plus minus x y : Int) (hp : 0 ≤ plus) (hm : 0 ≤ minus) :
    0 ≤ oneDist plus minus x y := by
  have h1 := Int.mul_nonneg hp (show 0 ≤ positivePart (y - x) by simp only [positivePart]; omega)
  have h2 := Int.mul_nonneg hm (show 0 ≤ positivePart (x - y) by simp only [positivePart]; omega)
  simp only [oneDist]; omega

theorem oneDist_triangle (plus minus x y z : Int) (hp : 0 ≤ plus) (hm : 0 ≤ minus) :
    oneDist plus minus x z ≤ oneDist plus minus x y + oneDist plus minus y z := by
  have hp0 : positivePart (z - x) ≤ positivePart (y - x) + positivePart (z - y) := by
    simp only [positivePart]; omega
  have hm0 : positivePart (x - z) ≤ positivePart (x - y) + positivePart (y - z) := by
    simp only [positivePart]; omega
  have hp1 := Int.mul_le_mul_of_nonneg_left hp0 hp
  have hm1 := Int.mul_le_mul_of_nonneg_left hm0 hm
  simp only [Int.mul_add] at hp1 hm1
  simp only [oneDist]; omega

def oneDirection (plus minus : Int) (hp : 0 ≤ plus) (hm : 0 ≤ minus) : Directional Int where
  dist := oneDist plus minus
  nonnegative := fun x y => oneDist_nonnegative plus minus x y hp hm
  self := by intro x; simp [oneDist, positivePart]
  triangle := fun x y z => oneDist_triangle plus minus x y z hp hm

/-- Finite weighted directional distance; dimension is not restricted to the
two-coordinate numerical fixture. -/
def weightedDirection (is : List ι) (plus minus : ι → Int)
    (hp : ∀ i ∈ is, 0 ≤ plus i) (hm : ∀ i ∈ is, 0 ≤ minus i) : Directional (ι → Int) where
  dist x y := RowMargin.total is (fun i => oneDist (plus i) (minus i) (x i) (y i))
  nonnegative := by
    intro x y
    exact RowMargin.total_nonneg is (fun i hi => oneDist_nonnegative _ _ _ _ (hp i hi) (hm i hi))
  self := by
    intro x
    simp [oneDist, positivePart, RowMargin.total_zero]
  triangle := by
    intro x y z
    rw [← RowMargin.total_add]
    exact RowMargin.total_mono is (fun i hi => oneDist_triangle _ _ _ _ _ (hp i hi) (hm i hi))

def Directional.reverse (d : Directional α) : Directional α where
  dist x y := d.dist y x
  nonnegative x y := d.nonnegative y x
  self x := d.self x
  triangle x y z := by have h := d.triangle z y x; omega

/-- Versioned support tokens are supplied by the current semantic binding;
equal numbers from unrelated contexts are not interchangeable tokens. -/
structure SupportedTerm (α : Type) where
  point : α
  value : Int
  support : List Nat
  deriving DecidableEq, Repr

def termValue (d : Directional α) (t : SupportedTerm α) (x : α) : Int :=
  t.value - d.dist x t.point

def Active (withdrawn : List Nat) (t : SupportedTerm α) : Prop :=
  ∀ k ∈ t.support, k ∉ withdrawn

instance (withdrawn : List Nat) (t : SupportedTerm α) : Decidable (Active withdrawn t) :=
  inferInstanceAs (Decidable (∀ k ∈ t.support, k ∉ withdrawn))

def Dominates (d : Directional α) (a b : SupportedTerm α) : Prop :=
  (∀ k ∈ a.support, k ∈ b.support) ∧ b.value + d.dist b.point a.point ≤ a.value

instance (d : Directional α) (a b : SupportedTerm α) : Decidable (Dominates d a b) :=
  inferInstanceAs (Decidable ((∀ k ∈ a.support, k ∈ b.support) ∧
    b.value + d.dist b.point a.point ≤ a.value))

theorem dominance_reflexive (d : Directional α) (a : SupportedTerm α) : Dominates d a a := by
  refine ⟨fun _ h => h, ?_⟩
  simp only [d.self, Int.add_zero]
  exact Int.le_refl _

theorem dominance_transitive (d : Directional α) (a b c : SupportedTerm α)
    (hab : Dominates d a b) (hbc : Dominates d b c) : Dominates d a c := by
  refine ⟨fun k hk => hbc.1 k (hab.1 k hk), ?_⟩
  have ht := d.triangle c.point b.point a.point
  have := hab.2
  have := hbc.2
  omega

theorem dominance_survives (d : Directional α) (a b : SupportedTerm α)
    (h : Dominates d a b) (withdrawn : List Nat) (hb : Active withdrawn b) :
    Active withdrawn a := by
  intro k hk
  exact hb k (h.1 k hk)

theorem dominance_bounds (d : Directional α) (a b : SupportedTerm α)
    (h : Dominates d a b) (x : α) : termValue d b x ≤ termValue d a x := by
  have ht := d.triangle x b.point a.point
  have := h.2
  simp only [termValue]
  omega

/-- The corresponding upper-envelope rule has the reversed distance and
negated heights.  Thus both bounds use the same verified reduction. -/
theorem upper_dominance (d : Directional α) (a b : Sample α)
    (h : a.hi + d.dist a.point b.point ≤ b.hi) (x : α) :
    upperTerm d a x ≤ upperTerm d b x := by
  have ht := d.triangle a.point b.point x
  simp only [upperTerm]
  omega

/-- Deterministic finite deletion. A term is removed only if an already
retained later term dominates it. Ties follow input order. Audit records are
not altered; this list is an evaluation index, not a minimum-size claim. -/
def prune (d : Directional α) : List (SupportedTerm α) → List (SupportedTerm α)
  | [] => []
  | a :: rest =>
    let kept := prune d rest
    if ∃ b ∈ kept, Dominates d b a then kept else a :: kept

theorem prune_subset (d : Directional α) (xs : List (SupportedTerm α)) :
    ∀ a ∈ prune d xs, a ∈ xs := by
  induction xs with
  | nil => simp [prune]
  | cons a rest ih =>
    intro b hb
    simp only [prune] at hb
    split at hb
    · exact List.mem_cons_of_mem _ (ih b hb)
    · simp only [List.mem_cons] at hb ⊢
      rcases hb with rfl | hb
      · exact Or.inl rfl
      · exact Or.inr (ih b hb)

theorem prune_covers (d : Directional α) (xs : List (SupportedTerm α)) :
    ∀ a ∈ xs, ∃ b ∈ prune d xs, Dominates d b a := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    intro x hx
    simp only [List.mem_cons] at hx
    simp only [prune]
    split <;> rename_i hd
    · rcases hx with rfl | hx
      · exact hd
      · exact ih x hx
    · rcases hx with rfl | hx
      · exact ⟨x, by simp, dominance_reflexive d x⟩
      · obtain ⟨b, hb, hdom⟩ := ih x hx
        exact ⟨b, List.mem_cons_of_mem _ hb, hdom⟩

/-- Both nonemptiness and all threshold queries are preserved for *every*
withdrawal set. This includes the all-withdrawn state, which stays empty. -/
theorem prune_preserves_queries (d : Directional α) (xs : List (SupportedTerm α))
    (withdrawn : List Nat) (x : α) (threshold : Int) :
    ((∃ a ∈ xs, Active withdrawn a) ↔ (∃ a ∈ prune d xs, Active withdrawn a)) ∧
    ((∀ a ∈ xs, Active withdrawn a → termValue d a x ≤ threshold) ↔
      (∀ a ∈ prune d xs, Active withdrawn a → termValue d a x ≤ threshold)) := by
  constructor
  · constructor
    · rintro ⟨a, ha, hlive⟩
      obtain ⟨b, hb, hdom⟩ := prune_covers d xs a ha
      exact ⟨b, hb, dominance_survives d b a hdom withdrawn hlive⟩
    · rintro ⟨a, ha, hlive⟩
      exact ⟨a, prune_subset d xs a ha, hlive⟩
  · constructor
    · intro h a ha hlive
      exact h a (prune_subset d xs a ha) hlive
    · intro h a ha hlive
      obtain ⟨b, hb, hdom⟩ := prune_covers d xs a ha
      exact Int.le_trans (dominance_bounds d b a hdom x)
        (h b hb (dominance_survives d b a hdom withdrawn hlive))

def optionalMaximum (xs : List β) (f : β → Int) : Option Int :=
  match xs with
  | [] => none
  | a :: rest => some (maxFold (f a) rest f)

theorem optionalMaximum_empty (xs : List β) (f : β → Int) :
    optionalMaximum xs f = none ↔ xs = [] := by
  cases xs <;> simp [optionalMaximum]

theorem optionalMaximum_queries (xs : List β) (f : β → Int) (t : Int) :
    (∃ u, optionalMaximum xs f = some u ∧ u ≤ t) ↔
    xs ≠ [] ∧ ∀ a ∈ xs, f a ≤ t := by
  cases xs with
  | nil => simp [optionalMaximum]
  | cons a rest =>
    simp only [optionalMaximum, Option.some.injEq, exists_eq_left']
    constructor
    · intro h
      refine ⟨by simp, ?_⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Int.le_trans (le_maxFold_seed _ _ _) h
      · exact Int.le_trans (le_maxFold_member _ _ _ _ hx) h
    · rintro ⟨_, h⟩
      exact maxFold_le _ _ _ _ (h a (by simp)) (fun x hx => h x (by simp [hx]))

def activeTerms (withdrawn : List Nat) (xs : List (SupportedTerm α)) :=
  xs.filter (fun a => decide (Active withdrawn a))

theorem activeTerms_member (withdrawn : List Nat) (xs : List (SupportedTerm α))
    (a : SupportedTerm α) : a ∈ activeTerms withdrawn xs ↔ a ∈ xs ∧ Active withdrawn a := by
  simp [activeTerms]

theorem activeTerms_nonempty (withdrawn : List Nat) (xs : List (SupportedTerm α)) :
    activeTerms withdrawn xs ≠ [] ↔ ∃ a ∈ xs, Active withdrawn a := by
  rw [← List.length_pos_iff, List.length_pos_iff_exists_mem]
  simp only [activeTerms_member]

/-- Exact numerical bound preservation follows from the same future-query
identifiability theorem used by the existing handoff layer. -/
theorem prune_preserves_bound (d : Directional α) (xs : List (SupportedTerm α))
    (withdrawn : List Nat) (x : α) :
    optionalMaximum (activeTerms withdrawn xs) (fun a => termValue d a x) =
      optionalMaximum (activeTerms withdrawn (prune d xs)) (fun a => termValue d a x) := by
  apply EvidenceDecoding.upper_identifiable (fun a b : Int => a ≤ b)
    (fun a => Int.le_refl a) (fun _ _ => Int.le_antisymm)
  · simp only [optionalMaximum_empty]
    have h := (prune_preserves_queries d xs withdrawn x 0).1
    have hn := activeTerms_nonempty withdrawn xs
    have hm := activeTerms_nonempty withdrawn (prune d xs)
    constructor <;> intro he
    · apply Classical.byContradiction
      intro hc
      have alive := h.mpr (hm.mp hc)
      exact (hn.mpr alive) he
    · apply Classical.byContradiction
      intro hc
      have alive := h.mp (hn.mp hc)
      exact (hm.mpr alive) he
  · intro threshold
    rw [optionalMaximum_queries, optionalMaximum_queries]
    have h := prune_preserves_queries d xs withdrawn x threshold
    simp only [activeTerms_nonempty]
    constructor
    · rintro ⟨hn, hb⟩
      refine ⟨h.1.mp hn, ?_⟩
      intro a ha
      have ha' := (activeTerms_member withdrawn (prune d xs) a).mp ha
      exact h.2.mp (fun b hmem hlive => hb b ((activeTerms_member withdrawn xs b).mpr
        ⟨hmem, hlive⟩)) a ha'.1 ha'.2
    · rintro ⟨hn, hb⟩
      refine ⟨h.1.mpr hn, ?_⟩
      intro a ha
      have ha' := (activeTerms_member withdrawn xs a).mp ha
      exact h.2.mpr (fun b hmem hlive => hb b ((activeTerms_member withdrawn (prune d xs) b).mpr
        ⟨hmem, hlive⟩)) a ha'.1 ha'.2


/-- The summary is sufficient only for the declared family of future queries
and withdrawals. The decoder is none on unreachable reports. Existence here
is classical, as in `EvidenceDecoding.exactDecoder_iff`, not a universal parser. -/
theorem query_complete_summary {History Query Withdrawal Code Answer : Type}
    (summary : Withdrawal → History → Code) (answer : Query → History → Answer)
    (sufficient : ∀ w x y, summary w x = summary w y → ∀ q, answer q x = answer q y) :
    ∃ decode : Query → Withdrawal → Code → Option Answer,
      (∀ q w x, decode q w (summary w x) = some (answer q x)) ∧
      (∀ q w r, (¬ ∃ x, summary w x = r) → decode q w r = none) := by
  have complete := (EvidenceDecoding.exactDecoder_iff
    (fun (_ : Query) (w : Withdrawal) (x : History) (r : Code) => summary w x = r)
    answer).mpr (by
      intro q w x y r hx hy
      exact sufficient w x y (hx.trans hy.symm) q)
  obtain ⟨decode, hc, hn⟩ := complete
  exact ⟨decode, fun q w x => hc q w x (summary w x) rfl, hn⟩

/-- If one omitted distinction changes a permitted future answer, no exact
decoder of that summary can answer that query for both histories. -/
theorem omitted_query_impossible {History Code Answer : Type}
    (summary : History → Code) (answer : History → Answer) (x y : History)
    (same : summary x = summary y) (different : answer x ≠ answer y) :
    ¬ ∃ decode : Code → Answer, ∀ h, decode (summary h) = answer h := by
  rintro ⟨decode, correct⟩
  exact different ((correct x).symm.trans ((congrArg decode same).trans (correct y)))

/-- Answering every independent bit query requires an injective encoding of
the whole profile. Combined with finite counting this yields the m-bit lower
bound; no bounded summary can preserve arbitrarily many independent answers. -/
theorem all_bit_queries_require_injection {Code : Type}
    (encode : (Fin n → Bool) → Code) (decode : Code → Fin n → Bool)
    (correct : ∀ profile key, decode (encode profile) key = profile key) :
    ∀ x y, encode x = encode y → x = y := by
  intro x y h
  funext key
  exact (correct x key).symm.trans
    ((congrArg (fun c => decode c key) h).trans (correct y key))

/-- Independent bits already exceed a two-bit display in the existing six
profile/four-future-query counterexample. The result is deliberately reused,
not attributed to a new information principle. -/
theorem two_bits_still_insufficient (left : Fin 4 → Nat) :
    ¬ ∃ (encode : EvidenceDecoding.TwoHigh → Fin 4)
      (decode : Fin 4 → Fin 4 → Bool),
      ∀ p k, decode (encode p) k =
        EvidenceDecoding.singletonAnswer (left k) (EvidenceDecoding.highAt p k) :=
  EvidenceDecoding.twoBits_insufficient left

def featureTable (cert : Fin n → Interval) (minus plus : Int) : List Interval :=
  List.ofFn (fun z => widen (cert z) minus plus)

theorem feature_table_size (cert : Fin n → Interval) (minus plus : Int) :
    (featureTable cert minus plus).length = n := by simp [featureTable]

/-- Arbitrarily many concrete states may use the same finite feature table
only when their omitted variation has a certified bound. This does not bound
the costs of feature extraction, original records, or obtaining that bound. -/
theorem feature_residual_sound {State : Type} (feature : State → Fin n)
    (score : State → Int) (abstract : Fin n → Int) (cert : Fin n → Interval)
    (minus plus : Int)
    (hc : ∀ z, (cert z).Contains (abstract z))
    (hr : ∀ s, -minus ≤ score s - abstract (feature s) ∧
      score s - abstract (feature s) ≤ plus) (s : State) :
    (widen (cert (feature s)) minus plus).Contains (score s) :=
  widen_sound _ _ _ _ _ (hc _) (hr s)

theorem same_feature_same_interval {State : Type} (feature : State → Fin n)
    (cert : Fin n → Interval) (minus plus : Int) (x y : State)
    (h : feature x = feature y) :
    widen (cert (feature x)) minus plus = widen (cert (feature y)) minus plus := by
  rw [h]

/-- Finite stopping is obtained only when each positive-rank observation
actually eliminates a pair of still-possible histories with different answers.
No existence of such an observation policy is asserted for an arbitrary model. -/
theorem informative_observations_stop {Answer : Type} [DecidableEq Answer]
    (live : Nat → Fin n → Bool) (answer : Fin n → Answer)
    (refines : ∀ t i, live (t+1) i → live t i)
    (informative : ∀ t, 0 < (EvidenceDecoding.reversalPairs (live t) answer).length →
      ∃ p ∈ EvidenceDecoding.reversalPairs (live t) answer,
        p ∉ EvidenceDecoding.reversalPairs (live (t+1)) answer) :
    ∃ t ≤ (EvidenceDecoding.reversalPairs (live 0) answer).length,
      ∀ x y, live t x → live t y → answer x = answer y := by
  obtain ⟨t, ht, hz⟩ := EvidenceDecoding.stops_within_initial_rank
    (fun t => (EvidenceDecoding.reversalPairs (live t) answer).length)
    (fun t hp => EvidenceDecoding.eliminated_pair_lowers_rank (refines t) (informative t hp))
  exact ⟨t, ht, (EvidenceDecoding.zero_reversals_iff _ _).mp hz⟩

namespace CompressionCounterexample

def direction : Directional Int := oneDirection 0 0 (by decide) (by decide)
def first : SupportedTerm Int := ⟨0, 5, [0]⟩
def backup : SupportedTerm Int := ⟨0, 5, [1]⟩

/-- Equal numeric bounds do not have interchangeable supports. Dropping the
backup merely because its current number matches loses the bound on withdrawal. -/
theorem numeric_only_deletion_loses_backup :
    optionalMaximum (activeTerms [0] [first, backup]) (fun a => termValue direction a 0) = some 5 ∧
    optionalMaximum (activeTerms [0] [first]) (fun a => termValue direction a 0) = none := by
  decide

theorem supported_pruning_keeps_backup :
    optionalMaximum (activeTerms [0] (prune direction [first, backup]))
      (fun a => termValue direction a 0) = some 5 := by
  rw [← prune_preserves_bound]
  exact numeric_only_deletion_loses_backup.1

end CompressionCounterexample


/-- A separately certified nondecreasing response with unit slope bound.
Contractivity of a dynamical matrix does not supply this assumption. -/
def UnitSlope (response : Int → Int) : Prop :=
  ∀ x y, x ≤ y → 0 ≤ response y - response x ∧ response y - response x ≤ y - x

/-- Signed grouped coefficients and certified response increments generate the
directional influence bound used by the envelope, rather than supplying that
bound as an unexplained conclusion. Rational slopes are represented by first
clearing their positive common denominator. -/
theorem signed_responses_influenced (is : List ι) (coeff : ι → Int)
    (response : ι → Int → Int) (slopes : ∀ i ∈ is, UnitSlope (response i)) (x y : Int) :
    RowMargin.total is (fun i => coeff i * response i y) -
      RowMargin.total is (fun i => coeff i * response i x) ≤
      oneDist (RowMargin.total is (fun i => positivePart (coeff i)))
        (RowMargin.total is (fun i => positivePart (-coeff i))) x y := by
  by_cases hxy : x ≤ y
  · have hg := (signed_group_bound is coeff (fun i => response i y - response i x)
        (y-x) (fun i hi => slopes i hi x y hxy)).2
    simp only [Int.mul_sub, RowMargin.total_sub, RowMargin.total_mul_right] at hg
    have hpos : positivePart (y-x) = y-x := by simp only [positivePart]; omega
    have hneg : positivePart (x-y) = 0 := by simp only [positivePart]; omega
    simpa only [oneDist, hpos, hneg, Int.mul_zero, Int.add_zero, Int.mul_sub] using hg
  · have hyx : y ≤ x := by omega
    have hg := (signed_group_bound is coeff (fun i => response i x - response i y)
        (x-y) (fun i hi => slopes i hi y x hyx)).1
    simp only [Int.mul_sub, RowMargin.total_sub, RowMargin.total_mul_right] at hg
    have hpos : positivePart (y-x) = 0 := by simp only [positivePart]; omega
    have hneg : positivePart (x-y) = x-y := by simp only [positivePart]; omega
    simp only [oneDist, hpos, hneg, Int.zero_add, Int.mul_zero, Int.mul_sub]
    omega

def signedResponseDirection (is : List ι) (coeff : ι → Int) : Directional Int :=
  oneDirection (RowMargin.total is (fun i => positivePart (coeff i)))
    (RowMargin.total is (fun i => positivePart (-coeff i)))
    (RowMargin.total_nonneg is (fun _ _ => by simp only [positivePart]; omega))
    (RowMargin.total_nonneg is (fun _ _ => by simp only [positivePart]; omega))

theorem signed_response_envelope_sound (is : List ι) (coeff : ι → Int)
    (response : ι → Int → Int) (slopes : ∀ i ∈ is, UnitSlope (response i))
    (head : Sample Int) (tail : List (Sample Int))
    (fits : SamplesFit head tail (fun x => RowMargin.total is (fun i => coeff i * response i x)))
    (x : Int) :
    (envelope (signedResponseDirection is coeff) head tail x).Contains
      (RowMargin.total is (fun i => coeff i * response i x)) := by
  apply envelope_sound _ head tail _ fits
  intro a b
  exact signed_responses_influenced is coeff response slopes a b


instance (d : Directional α) (head : Sample α) (tail : List (Sample α)) :
    Decidable (SamplesConsistent d head tail) :=
  inferInstanceAs (Decidable (∀ i ∈ head :: tail, ∀ j ∈ head :: tail,
    i.lo ≤ j.hi + d.dist j.point i.point))

/-- Check the entire observation system, not only ordering at the one queried
action. An inconsistent system can have an ordered interval at a distant
action, so testing the target interval alone does not establish consistency. -/
def checkedEnvelope (current inhabited : Bool) (d : Directional α)
    (head : Sample α) (tail : List (Sample α)) (x : α) (threshold : Int) :
    Option BeaconEvidence.Review :=
  if SamplesConsistent d head tail then
    checkedReview current inhabited (envelope d head tail x) threshold
  else none

theorem checkedEnvelope_rejects_inconsistent (current inhabited : Bool)
    (d : Directional α) (head : Sample α) (tail : List (Sample α))
    (x : α) (threshold : Int) (hc : ¬ SamplesConsistent d head tail) :
    checkedEnvelope current inhabited d head tail x threshold = none := by
  simp [checkedEnvelope, hc]

theorem checkedEnvelope_sound (current inhabited : Bool) (d : Directional α)
    (head : Sample α) (tail : List (Sample α)) (g : α → Int)
    (fits : SamplesFit head tail g) (influence : Influenced d g) (x : α) (threshold : Int) :
    (checkedEnvelope current inhabited d head tail x threshold = some .nonApplicable →
      g x ≤ threshold) ∧
    (checkedEnvelope current inhabited d head tail x threshold = some .required →
      threshold < g x) := by
  rw [checkedEnvelope, if_pos (fits_implies_consistent d head tail g fits influence)]
  exact checkedReview_sound current inhabited _ threshold _ (envelope_sound d head tail g fits influence x)

end ResponsibilityOS.AssuranceEvolution

namespace ResponsibilityOS.AssuranceEvolution.BeaconCase
open ObservationClosure
open RowMargin (total)

/-- The doubled public kernel grid at matrix scale 9600.  State values below
are separately scaled by 9600.  The normalized operator is
[[1/8,-1/9600],[-1/9600,1/8]]. -/
def matrix (i j : Nat) : Int :=
  if i = j then 321784246844726400 else 38307648433896

theorem diagonal_value : diag 9600 = 367753424965401600 := by decide

theorem matrix_in_boxes :
    ∀ i ∈ List.range 2, ∀ j ∈ List.range 2, inBox 9600 matrix i j := by
  have finite : ∀ i j : Fin 2, inBox 9600 matrix i.val j.val := by
    unfold inBox
    decide
  intro i hi j hj
  exact finite ⟨i, List.mem_range.mp hi⟩ ⟨j, List.mem_range.mp hj⟩

theorem derived_contraction (i : Nat) (hi : i < 2) :
    mass (List.range 2) (op (diag 9600) matrix i) ≤ 60525849241804800 := by
  have h := (beacon_contraction hi 9600 0 (by decide) matrix
    (matrix_in_boxes i (List.mem_range.mpr hi))).1
  simpa using h

def forcing (c : Int) (t i : Nat) : Int :=
  if t = 0 then (if i = 0 then 9600*c else 0)
  else if t = 1 then (if i = 1 then 48000 else 0)
  else 0

def trajectory (c : Int) (t i : Nat) : Int :=
  if t = 0 then 0
  else if t = 1 then (if i = 0 then 9600*c else 0)
  else if t = 2 then (if i = 0 then 1200*c else 48000-c)
  else 0

/-- A symbolic family of actual two-step executions, not an assumed terminal
score.  The equations are the same integer-grid equations as beacon_dynamic. -/
theorem primitive_trajectory (c : Int) (t : Nat) (ht : t < 2)
    (i : Nat) (hi : i ∈ List.range 2) :
    diag 9600 * trajectory c (t+1) i =
      dot (List.range 2) (op (diag 9600) matrix i) (trajectory c t) +
        diag 9600 * forcing c t i := by
  have it : i = 0 ∨ i = 1 := by have := List.mem_range.mp hi; omega
  have tt : t = 0 ∨ t = 1 := by omega
  rcases it with rfl | rfl <;> rcases tt with rfl | rfl <;>
    simp [diagonal_value, trajectory, forcing, dot, total, op, matrix,
      List.range_succ, Int.mul_sub, Int.mul_add, Int.mul_assoc] <;> omega

def score (c : Int) : Int := 48000-c

theorem terminal_score (c : Int) (hc : 0 ≤ c) (hC : c ≤ 10) :
    max (mag (trajectory c 2 0)) (mag (trajectory c 2 1)) = score c := by
  have p : 0 ≤ 1200*c := by omega
  have q : 0 ≤ 48000-c := by omega
  simp only [trajectory, show ¬ (2:Nat) = 0 by decide,
    show ¬ (2:Nat) = 1 by decide, if_false, if_pos, Nat.zero_ne_one,
    Nat.one_ne_zero, mag_nonnegative_eq p, mag_nonnegative_eq q, score]
  omega

theorem score_direction (x y : Int) : score y - score x ≤ max (x-y) 0 := by
  simp only [score]
  omega

theorem admissible_iff (c : Int) : score c ≤ 47996 ↔ 4 ≤ c := by
  simp only [score]
  omega

/-- Contraction does not imply that the score increases with the intervention. -/
theorem decreasing_counterexample :
    score 10 < score 0 ∧ score 10 ≤ 47996 ∧ 47996 < score 0 := by decide

/-- Exact, noise-free observations and an independent one-grid-unit initial
prior imply zero initial state through the existing Beacon residual theorem.
The prior is on this integer state grid, not on arbitrary real states. -/
theorem observed_zero_initial (x : Nat → Int)
    (prior : ∀ i ∈ List.range 2, mag (x i) ≤ 1)
    (observed : ∀ i ∈ List.range 2, dot (List.range 2) (matrix i) x = 0)
    (j : Nat) (hj : j < 2) : x j = 0 := by
  have h := beacon_static hj 9600 0 1 (by decide) matrix x (fun _ => 0)
    1 0 (by decide) (by decide) matrix_in_boxes prior
    (fun i hi _ => by rw [observed i hi]; simp [mag])
  have delta : uniformDelta 9600 0 = 60525849241804800 := by decide
  simp only [diagonal_value, delta, geometric, Int.pow_succ, Int.pow_zero,
    Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.mul_one, Int.one_mul,
    dot, RowMargin.total_zero, Int.sub_zero] at h
  rw [mag_product] at h
  have md : mag 367753424965401600 = 367753424965401600 := by decide
  rw [md] at h
  have nonneg := mag_nonnegative (x j)
  have zero : mag (x j) = 0 := by omega
  have hz : (x j).natAbs = 0 := by unfold mag at zero; omega
  exact Int.natAbs_eq_zero.mp hz

/-- The concrete terminal score is also obtained from arbitrary primitive
executions with the declared observations and inputs.  No terminal bound is
included among the premises. -/
theorem observed_terminal (c : Int) (x : Nat → Nat → Int)
    (prior : ∀ i ∈ List.range 2, mag (x 0 i) ≤ 1)
    (observed : ∀ i ∈ List.range 2, dot (List.range 2) (matrix i) (x 0) = 0)
    (steps : ∀ t, t < 2 → ∀ i ∈ List.range 2,
      diag 9600*x (t+1) i = dot (List.range 2) (op (diag 9600) matrix i) (x t) +
        diag 9600*forcing c t i) :
    x 2 0 = 1200*c ∧ x 2 1 = score c := by
  have z0 := observed_zero_initial (x 0) prior observed 0 (by decide)
  have z1 := observed_zero_initial (x 0) prior observed 1 (by decide)
  have a0 := steps 0 (by decide) 0 (by decide)
  have a1 := steps 0 (by decide) 1 (by decide)
  have b0 := steps 1 (by decide) 0 (by decide)
  have b1 := steps 1 (by decide) 1 (by decide)
  simp [diagonal_value, dot, total, op, matrix, forcing, List.range_succ, z0, z1,
    Int.mul_sub, Int.mul_add, Int.mul_assoc] at a0 a1 b0 b1
  simp only [score]
  omega

/-- A changed plant and changed final input, in the same state grid.  Both
plants lie in the public kernel boxes, but their evidence is not interchangeable. -/
def changedMatrix (i j : Nat) : Int :=
  if i = j then 321745939196292504 else 38307648433896

theorem changed_matrix_in_boxes :
    ∀ i ∈ List.range 2, ∀ j ∈ List.range 2, inBox 9600 changedMatrix i j := by
  have finite : ∀ i j : Fin 2, inBox 9600 changedMatrix i.val j.val := by
    unfold inBox
    decide
  intro i hi j hj
  exact finite ⟨i, List.mem_range.mp hi⟩ ⟨j, List.mem_range.mp hj⟩

def oldOperator (i j : Nat) : Int := if i = j then 1200 else -1
def newOperator (i j : Nat) : Int := if i = j then 1201 else -1

theorem operator_representation (i j : Nat) :
    op (diag 9600) matrix i j = 38307648433896*oldOperator i j ∧
    op (diag 9600) changedMatrix i j = 38307648433896*newOperator i j := by
  by_cases h : i = j <;>
    simp [op, matrix, changedMatrix, diagonal_value, oldOperator, newOperator, h]

def changedForcing (t i : Nat) : Int :=
  if t = 0 then (if i = 0 then 96000 else 0)
  else if t = 1 then (if i = 1 then 48096 else 0)
  else 0

def changedTrajectory (t i : Nat) : Int :=
  if t = 0 then 0
  else if t = 1 then (if i = 0 then 96000 else 0)
  else if t = 2 then (if i = 0 then 12010 else 48086)
  else 0

theorem changed_primitive_trajectory (t : Nat) (ht : t < 2)
    (i : Nat) (hi : i ∈ List.range 2) :
    9600*changedTrajectory (t+1) i =
      dot (List.range 2) (newOperator i) (changedTrajectory t) + 9600*changedForcing t i := by
  have it : i = 0 ∨ i = 1 := by have := List.mem_range.mp hi; omega
  have tt : t = 0 ∨ t = 1 := by omega
  rcases it with rfl | rfl <;> rcases tt with rfl | rfl <;>
    decide

/-- The change budget is derived by the existing different-model induction,
including the row mismatch and the changed input.  106/9600 = 53/4800 in
physical units.  It is not a supplied final-error assumption. -/
theorem model_change_coordinate_bound (i : Nat) (hi : i ∈ List.range 2) :
    mag (trajectory 10 2 i - changedTrajectory 2 i) ≤ 106 := by
  have h := model_paired_bound (List.range 2)
    (fun _ => oldOperator) (fun _ => newOperator) (trajectory 10) changedTrajectory
    (forcing 10) changedForcing 9600 1202 0
    (fun t => if t = 0 then 0 else 96000) (fun _ => 1)
    (fun t => if t = 0 then 0 else 96) 2 (by decide)
    (by
      intro t ht j hj
      have jj : j = 0 ∨ j = 1 := by have := List.mem_range.mp hj; omega
      rcases jj with rfl | rfl <;> dsimp only <;> decide)
    (by intro j hj; simp [trajectory, changedTrajectory, mag])
    (by
      intro t ht j hj
      have jj : j = 0 ∨ j = 1 := by have := List.mem_range.mp hj; omega
      have tt : t = 0 ∨ t = 1 := by omega
      rcases jj with rfl | rfl <;> rcases tt with rfl | rfl <;> decide)
    (by
      intro t ht j hj
      have jj : j = 0 ∨ j = 1 := by have := List.mem_range.mp hj; omega
      rcases jj with rfl | rfl <;> dsimp only <;> decide)
    (by
      intro t ht j hj
      have jj : j = 0 ∨ j = 1 := by have := List.mem_range.mp hj; omega
      have tt : t = 0 ∨ t = 1 := by omega
      rcases jj with rfl | rfl <;> rcases tt with rfl | rfl <;> decide)
    (by
      intro t ht j hj
      have jj : j = 0 ∨ j = 1 := by have := List.mem_range.mp hj; omega
      have tt : t = 0 ∨ t = 1 := by omega
      rcases jj with rfl | rfl <;> rcases tt with rfl | rfl <;> decide)
    changed_primitive_trajectory i hi
  change 92160000 * mag (trajectory 10 2 i - changedTrajectory 2 i) ≤ 9768960000 at h
  omega

theorem model_change_score_bound :
    mag (score 10 - max (mag (changedTrajectory 2 0)) (mag (changedTrajectory 2 1))) ≤ 106 := by
  have h := model_change_coordinate_bound 1 (by decide)
  have eq : max (mag (changedTrajectory 2 0)) (mag (changedTrajectory 2 1)) =
      changedTrajectory 2 1 := by decide
  rw [eq]
  exact h

theorem naive_model_reuse_fails :
    score 10 ≤ 47996 ∧
      47996 < max (mag (changedTrajectory 2 0)) (mag (changedTrajectory 2 1)) := by decide

/-- Another public-box plant. Its two consecutive inputs cancel partly only
when their response is actually shared. Contraction alone cannot certify that
equality. -/
def sharingMatrix (i j : Nat) : Int :=
  if i = j then 413722603086076800 else 38307648433896

theorem sharing_matrix_in_boxes :
    ∀ i ∈ List.range 2, ∀ j ∈ List.range 2, inBox 9600 sharingMatrix i j := by
  have finite : ∀ i j : Fin 2, inBox 9600 sharingMatrix i.val j.val := by
    unfold inBox
    decide
  intro i hi j hj
  exact finite ⟨i, List.mem_range.mp hi⟩ ⟨j, List.mem_range.mp hj⟩

def sharingForcing (a b : Int) (t i : Nat) : Int :=
  if i = 0 then (if t = 0 then 9600*a else if t = 1 then 9600*b else 0) else 0

def sharingTrajectory (a b : Int) (t i : Nat) : Int :=
  if t = 0 then 0
  else if t = 1 then (if i = 0 then 9600*a else 0)
  else if t = 2 then (if i = 0 then 9600*b-1200*a else -a)
  else 0

theorem sharing_primitive_trajectory (a b : Int) (t : Nat) (ht : t < 2)
    (i : Nat) (hi : i ∈ List.range 2) :
    diag 9600 * sharingTrajectory a b (t+1) i =
      dot (List.range 2) (op (diag 9600) sharingMatrix i) (sharingTrajectory a b t) +
        diag 9600 * sharingForcing a b t i := by
  have it : i = 0 ∨ i = 1 := by have := List.mem_range.mp hi; omega
  have tt : t = 0 ∨ t = 1 := by omega
  rcases it with rfl | rfl <;> rcases tt with rfl | rfl <;>
    simp [diagonal_value, sharingTrajectory, sharingForcing, dot, total, op, sharingMatrix,
      List.range_succ, Int.mul_sub, Int.mul_add, Int.mul_assoc] <;> omega

theorem shared_response_safe (q : Int) (h0 : 0 ≤ q) (h8 : q ≤ 8) :
    max (mag (sharingTrajectory q q 2 0)) (mag (sharingTrajectory q q 2 1)) ≤ 67200 := by
  have a : -67200 ≤ 9600*q-1200*q := by omega
  have b : 9600*q-1200*q ≤ 67200 := by omega
  have d : -67200 ≤ -q := by omega
  have e : -q ≤ 67200 := by omega
  have h := mag_bound a b
  have k := mag_bound d e
  change max (mag (9600*q-1200*q)) (mag (-q)) ≤ 67200
  omega

theorem sharing_withdrawal_counterexample :
    max (mag (sharingTrajectory 0 8 2 0)) (mag (sharingTrajectory 0 8 2 1)) = 76800 ∧
      72000 < max (mag (sharingTrajectory 0 8 2 0)) (mag (sharingTrajectory 0 8 2 1)) := by decide

end ResponsibilityOS.AssuranceEvolution.BeaconCase

namespace ResponsibilityOS.AssuranceEvolution.Integration
open ObservationClosure

/-! ## Domain-local reception of heterogeneous evidence

The physical branch consumes the directional envelopes of two measured actions.
The AI branch is a different, scalar two-run dynamics. The cyber branch is a
finite command model. A common contract does not make their state spaces,
units, or underlying proofs identical. Registry truth is an external boundary;
verified packet equality never authenticates the registry itself.
-/

inductive Domain where
  | physical | ai | cyber
  deriving DecidableEq, Repr

def domains : List Domain := [.physical, .ai, .cyber]

structure Anchor where
  subject : String
  purpose : String
  revision : Nat
  deriving DecidableEq, Repr

structure Scope where
  subject : String
  action : String
  owner : String
  generation : Nat
  deriving DecidableEq, Repr

/-- Numeric units and model meaning belong to the local context. A rule change
changes the verdict binding without changing the numerical evidence. -/
structure Context where
  model : String
  unit : String
  calibration : Nat
  rule : Nat
  threshold : Int
  parameter : Int
  scale : Int
  deriving DecidableEq, Repr

structure Evidence where
  id : String
  tag : String
  revision : Nat
  body : String
  live : Bool
  trusted : Bool
  deriving DecidableEq, Repr

structure Snapshot where
  anchor : Anchor
  scope : Scope
  physical : Context
  ai : Context
  cyber : Context
  evidence : List Evidence
  deriving DecidableEq, Repr

def context (s : Snapshot) : Domain → Context
  | .physical => s.physical
  | .ai => s.ai
  | .cyber => s.cyber

/-- The common registry root is a genuine shared dependency. The two physical
samples are alternative support for partial knowledge, not interchangeable
observations of an arbitrary new model. -/
def dependencies : Domain → List String
  | .physical => ["registry", "physical-model", "sample-A", "sample-B", "model-delta"]
  | .ai => ["registry", "ai-model", "ai-input"]
  | .cyber => ["registry", "sandbox"]

structure View where
  anchor : Anchor
  scope : Scope
  context : Context
  evidence : List Evidence
  deriving DecidableEq, Repr

def view (s : Snapshot) (d : Domain) : View :=
  ⟨s.anchor, s.scope, context s d,
    s.evidence.filter (fun e => decide (e.tag ∈ dependencies d))⟩

def expectedBody : String → String
  | "registry" => "registry-key-v1"
  | "physical-model" => "signed-Beacon;zero-start;u0=(c,0);u1=(0,5);horizon=2"
  | "sample-A" => "c=0;lo=48000;hi=48000;scale=9600"
  | "sample-B" => "c=10;lo=47990;hi=47990;scale=9600"
  | "model-delta" => "old-c=10;diag=1200-to-1201;input=48000-to-48096;bound=106;scale=9600"
  | "ai-model" => "2*x_next=x+2*u;horizon=2"
  | "ai-input" => "shared-start;abs(input-difference)<=local-scale"
  | "sandbox" => "sandbox-enforcement-active;erase-suppressed"
  | _ => "unsupported"

def present (v : View) (tag : String) : Bool :=
  v.evidence.any (fun e => decide (e.tag = tag ∧ e.revision = 1 ∧
    e.body = expectedBody tag) && e.live && e.trusted)

/-- These strings select the mathematical models implemented here. Other
models require a new adapter and proof, not a renamed packet. -/
def supported (v : View) : Domain → Bool
  | .physical => decide (v.anchor.subject = v.scope.subject ∧
      (v.context.model = "beacon-two-step-signed" ∨
        (v.context.model = "beacon-two-step-changed" ∧ v.context.parameter = 10)) ∧
      v.context.unit = "state/9600" ∧
      v.context.calibration = 1 ∧ v.context.scale = 9600 ∧ 0 ≤ v.context.parameter ∧ v.context.parameter ≤ 10)
  | .ai => decide (v.anchor.subject = v.scope.subject ∧
      v.context.model = "scalar-half-two-run" ∧ v.context.unit = "four-times-state" ∧
      v.context.calibration = 1 ∧ 0 < v.context.scale)
  | .cyber => decide (v.anchor.subject = v.scope.subject ∧
      v.context.model = "finite-command-sandbox" ∧ v.context.unit = "erase-risk" ∧
      v.context.calibration = 1 ∧ v.context.scale = 1)

def ready (v : View) : Domain → Bool
  | .physical => supported v .physical && present v "registry" &&
      present v "physical-model" && (present v "sample-A" || present v "sample-B") &&
      (if v.context.model = "beacon-two-step-changed" then present v "model-delta" else true)
  | .ai => supported v .ai && present v "registry" &&
      present v "ai-model" && present v "ai-input"
  | .cyber => supported v .cyber && present v "registry"

def decreasing : Directional Int where
  dist x y := max (x-y) 0
  nonnegative := by intro x y; omega
  self := by intro x; simp
  triangle := by intro x y z; omega

def sampleA : Sample Int := ⟨0, 48000, 48000⟩
def sampleB : Sample Int := ⟨10, 47990, 47990⟩
def physicalScore (c : Int) : Int := 48000-c

/-- The actual same evidence used in the learning example is used by this
issuer. Absence of both sources is handled by ready, never by a vacuous max. -/
def physicalInterval (v : View) : Interval :=
  if present v "sample-A" then
    envelope decreasing sampleA (if present v "sample-B" then [sampleB] else [])
      v.context.parameter
  else envelope decreasing sampleB [] v.context.parameter

theorem decreasing_influence : Influenced decreasing physicalScore := by
  intro x y
  simp only [physicalScore, decreasing]
  omega

theorem sampleA_valid : sampleA.lo ≤ physicalScore sampleA.point ∧
    physicalScore sampleA.point ≤ sampleA.hi := by decide

theorem sampleB_valid : sampleB.lo ≤ physicalScore sampleB.point ∧
    physicalScore sampleB.point ≤ sampleB.hi := by decide

theorem physical_interval_sound (v : View) :
    (physicalInterval v).Contains (physicalScore v.context.parameter) := by
  unfold physicalInterval
  split
  · apply envelope_sound decreasing sampleA _ physicalScore
    · intro i hi
      by_cases hb : present v "sample-B" = true
      · simp only [hb, ↓reduceIte] at hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact sampleA_valid
        · have eq : i = sampleB := by simpa using hi
          subst i
          exact sampleB_valid
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hi
        subst i
        exact sampleA_valid
    · exact decreasing_influence
  · apply envelope_sound decreasing sampleB [] physicalScore
    · intro i hi
      have eq : i = sampleB := by simpa using hi
      subst i
      exact sampleB_valid
    · exact decreasing_influence

/-- This certified changed model is deliberately specific: the operator,
changed input, action 10 and common units are all fixed by the proven bridge.
A different change needs another proven adapter. -/
def physicalValue (v : View) : Int :=
  if v.context.model = "beacon-two-step-changed" then
    max (mag (BeaconCase.changedTrajectory 2 0)) (mag (BeaconCase.changedTrajectory 2 1))
  else physicalScore v.context.parameter

def sourceView (v : View) : View :=
  {v with context := {v.context with parameter := 10}}

def certifiedPhysicalInterval (v : View) : Interval :=
  if v.context.model = "beacon-two-step-changed" then
    widen (physicalInterval (sourceView v)) 106 106
  else physicalInterval v

theorem certified_physical_interval_sound (v : View) :
    (certifiedPhysicalInterval v).Contains (physicalValue v) := by
  by_cases changed : v.context.model = "beacon-two-step-changed"
  · simp only [certifiedPhysicalInterval, physicalValue, changed, ↓reduceIte]
    apply widen_sound (physicalInterval (sourceView v)) (physicalScore 10) _ 106 106
    · exact physical_interval_sound (sourceView v)
    · have bound := BeaconCase.model_change_score_bound
      let newValue := max (mag (BeaconCase.changedTrajectory 2 0))
        (mag (BeaconCase.changedTrajectory 2 1))
      have hi : BeaconCase.score 10-newValue ≤ mag (BeaconCase.score 10-newValue) :=
        Int.le_natAbs
      have lo : -(BeaconCase.score 10-newValue) ≤ mag (BeaconCase.score 10-newValue) := by
        have h : -(BeaconCase.score 10-newValue) ≤
            (-(BeaconCase.score 10-newValue)).natAbs := Int.le_natAbs
        simpa only [Int.natAbs_neg, mag] using h
      change -106 ≤ newValue-physicalScore 10 ∧ newValue-physicalScore 10 ≤ 106
      change mag (BeaconCase.score 10-newValue) ≤ 106 at bound
      change physicalScore 10-newValue ≤ mag (BeaconCase.score 10-newValue) at hi
      change -(physicalScore 10-newValue) ≤ mag (BeaconCase.score 10-newValue) at lo
      omega
  · simp only [certifiedPhysicalInterval, physicalValue, changed, ↓reduceIte]
    exact physical_interval_sound v

/-- AI state numerators live on the local scale. The recurrence is derived
from two runs, not from a Boolean claim that their effects are bounded. -/
structure AIWorld where
  x : Nat → Int
  z : Nat → Int
  u : Nat → Int
  v : Nat → Int

structure AIPremises (scale : Int) (w : AIWorld) : Prop where
  initial : w.x 0 = w.z 0
  input : ∀ t, t < 2 → mag (w.u t-w.v t) ≤ scale
  leftStep : ∀ t, t < 2 → 2*w.x (t+1) = w.x t+2*w.u t
  rightStep : ∀ t, t < 2 → 2*w.z (t+1) = w.z t+2*w.v t

def aiScore (w : AIWorld) : Int := 4*mag (w.x 2-w.z 2)

theorem ai_score_bound (scale : Int) (w : AIWorld) (h : AIPremises scale w) :
    0 ≤ aiScore w ∧ aiScore w ≤ 6*scale := by
  have b := paired_trajectory_bound [()] (fun _ _ _ => 1)
    (fun t _ => w.x t) (fun t _ => w.z t) (fun t _ => w.u t) (fun t _ => w.v t)
    2 1 0 (fun _ => scale) 2 (by decide)
    (by intro t ht i hi; simp [mass, RowMargin.total, mag])
    (by intro i hi; simp [h.initial, mag])
    (by intro t ht i hi; exact h.input t ht)
    (by intro t ht i hi; simpa [dot, RowMargin.total] using h.leftStep t ht)
    (by intro t ht i hi; simpa [dot, RowMargin.total] using h.rightStep t ht)
    () (by simp)
  constructor
  · exact Int.mul_nonneg (by decide) (mag_nonnegative _)
  · simp only [pairedNumerator, perturbationNumerator] at b
    dsimp [aiScore]
    omega

inductive Operation where
  | read | write | erase
  deriving DecidableEq, Repr

/-- This is a transition model, not a proposition that the bad operation
never occurs. A live sandbox certificate asserts the enforcement state. -/
structure CyberWorld where
  sandboxActive : Bool
  requested : Operation
  deriving DecidableEq, Repr

def executedCommand (w : CyberWorld) : Option Operation :=
  if w.sandboxActive && decide (w.requested = .erase) then none else some w.requested

def cyberScore (w : CyberWorld) : Int :=
  match executedCommand w with
  | some .erase => 1
  | _ => 0

def CyberPremises (v : View) (w : CyberWorld) : Prop :=
  present v "sandbox" = true → w.sandboxActive = true

def cyberInterval (v : View) : Interval :=
  ⟨0, if present v "sandbox" then 0 else 1⟩

theorem cyber_interval_sound (v : View) (w : CyberWorld) (h : CyberPremises v w) :
    (cyberInterval v).Contains (cyberScore w) := by
  by_cases hs : present v "sandbox" = true
  · have active := h hs
    rcases w with ⟨enforced, command⟩
    cases command <;> simp_all [cyberInterval, Interval.Contains, cyberScore, executedCommand]
  · rcases w with ⟨enforced, command⟩
    cases enforced <;> cases command <;>
      simp [cyberInterval, hs, Interval.Contains, cyberScore, executedCommand]

def computedInterval (v : View) : Domain → Interval
  | .physical => certifiedPhysicalInterval v
  | .ai => ⟨0, 6*v.context.scale⟩
  | .cyber => cyberInterval v

/-- Re-evaluating a local rule preserves its certified numeric interval. The
new rule remains in the source View, so its old certificate cannot be accepted
as a current one merely because the interval happens to be equal. -/
theorem threshold_change_preserves_interval (v : View) (d : Domain)
    (newRule : Nat) (newThreshold : Int) :
    computedInterval {v with context := {v.context with rule := newRule, threshold := newThreshold}} d = computedInterval v d := by
  cases d <;> rfl

/-- `none` records unavailable or invalid evidence. Required and hold both
create review work; neither automatically authorizes an action. -/
structure LocalCertificate where
  domain : Domain
  source : View
  lower : Int
  upper : Int
  review : Option BeaconEvidence.Review
  deriving DecidableEq, Repr

def computeLocal (v : View) (d : Domain) : LocalCertificate :=
  let i := computedInterval v d
  ⟨d, v, i.lo, i.hi, checkedReview (ready v d) true i v.context.threshold⟩

def issueLocal (s : Snapshot) (d : Domain) : LocalCertificate := computeLocal (view s d) d

structure Packet where
  source : Snapshot
  physical : LocalCertificate
  ai : LocalCertificate
  cyber : LocalCertificate
  deriving DecidableEq, Repr

def Packet.local (p : Packet) : Domain → LocalCertificate
  | .physical => p.physical
  | .ai => p.ai
  | .cyber => p.cyber

def issue (s : Snapshot) : Packet :=
  ⟨s, issueLocal s .physical, issueLocal s .ai, issueLocal s .cyber⟩

def verify (s : Snapshot) (p : Packet) : Bool := decide (p = issue s)

theorem issued_local (s : Snapshot) (d : Domain) :
    (issue s).local d = issueLocal s d := by cases d <;> rfl

theorem verified_exact {s : Snapshot} {p : Packet} (ok : verify s p = true) :
    p = issue s := of_decide_eq_true ok

theorem stale_packet_rejected (old current : Snapshot) (changed : old ≠ current) :
    verify current (issue old) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have eq := congrArg Packet.source (verified_exact h)
  exact changed eq

theorem local_projection_suffices (old current : Snapshot) (d : Domain)
    (same : view old d = view current d) : issueLocal old d = issueLocal current d := by
  simp only [issueLocal, same]

def reuseLocal (previous : Packet) (current : Snapshot) (d : Domain) : LocalCertificate :=
  if (previous.local d).source = view current d then previous.local d
  else issueLocal current d

/-- This is an actual old checked value, not a promise that arbitrary caches
are sound. Equality includes content, version, trust and liveness of every
projected record. It is sufficient rather than necessary for safe reuse. -/
theorem reused_verified_equals_full (old current : Snapshot) (previous : Packet)
    (verified : verify old previous = true) (d : Domain) :
    reuseLocal previous current d = issueLocal current d := by
  rw [verified_exact verified]
  unfold reuseLocal
  rw [issued_local]
  by_cases same : (issueLocal old d).source = view current d
  · simp only [same, ↓reduceIte]
    exact local_projection_suffices old current d same
  · simp only [same, ↓reduceIte]

def refreshed (previous : Packet) (current : Snapshot) : Packet :=
  ⟨current, reuseLocal previous current .physical,
    reuseLocal previous current .ai, reuseLocal previous current .cyber⟩

theorem refresh_equals_full (old current : Snapshot) (previous : Packet)
    (verified : verify old previous = true) : refreshed previous current = issue current := by
  simp only [refreshed, issue,
    reused_verified_equals_full old current previous verified]

/-- The fixed physical generator has one exact score for each action; its
primitive signed Beacon realization is proved separately below. The AI and
cyber worlds have different types and separate assumptions. -/
def World : Domain → Type
  | .physical => Unit
  | .ai => AIWorld
  | .cyber => CyberWorld

def Premises (s : Snapshot) : (d : Domain) → World d → Prop
  | .physical, _ => True
  | .ai, w => AIPremises s.ai.scale w
  | .cyber, w => CyberPremises (view s .cyber) w

def score (s : Snapshot) : (d : Domain) → World d → Int
  | .physical, _ => physicalValue (view s .physical)
  | .ai, w => aiScore w
  | .cyber, w => cyberScore w

/-- Every ready model has an admissible world independently of the review
label. This justifies the true inhabited flag used in the executable adapter;
a positive conclusion is never obtained from an empty class of worlds. -/
theorem ready_models_inhabited (s : Snapshot) (d : Domain)
    (h : ready (view s d) d = true) : ∃ w : World d, Premises s d w := by
  cases d with
  | physical => exact ⟨(), True.intro⟩
  | cyber => exact ⟨⟨true, .read⟩, fun _ => rfl⟩
  | ai =>
    have positive : 0 < s.ai.scale := by
      by_cases hp : 0 < s.ai.scale
      · exact hp
      · simp [ready, supported, view, context, hp] at h
    let w : AIWorld := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
    refine ⟨w, ⟨rfl, ?_, ?_, ?_⟩⟩
    · intro t ht
      change mag (0-0) ≤ s.ai.scale
      have zero : mag (0-0) = 0 := by decide
      rw [zero]
      omega
    · intro t ht
      rfl
    · intro t ht
      rfl

theorem issued_nonempty (s : Snapshot) (d : Domain)
    (accepted : (issueLocal s d).review.isSome = true) :
    ∃ w : World d, Premises s d w := by
  apply ready_models_inhabited s d
  by_cases h : ready (view s d) d = true
  · exact h
  · simp [issueLocal, computeLocal, checkedReview, h] at accepted

theorem computed_interval_sound (s : Snapshot) (d : Domain) (w : World d)
    (premises : Premises s d w) :
    (computedInterval (view s d) d).Contains (score s d w) := by
  cases d with
  | physical => exact certified_physical_interval_sound (view s .physical)
  | ai => exact ai_score_bound s.ai.scale w premises
  | cyber => exact cyber_interval_sound (view s .cyber) w premises

theorem issued_decision_sound (s : Snapshot) (d : Domain) (w : World d)
    (premises : Premises s d w) :
    ((issueLocal s d).review = some .nonApplicable → score s d w ≤ (context s d).threshold) ∧
    ((issueLocal s d).review = some .required → (context s d).threshold < score s d w) := by
  exact checkedReview_sound (ready (view s d) d) true
    (computedInterval (view s d) d) (context s d).threshold (score s d w)
    (computed_interval_sound s d w premises)

/-! ## Current reception, independent records, and obligation preservation -/

def name : Domain → String
  | .physical => "physical"
  | .ai => "ai-intervention"
  | .cyber => "cyber-command"

def reviewDuty (s : Snapshot) (d : Domain) : Lineage.Duty :=
  ⟨s.scope.subject, s.scope.generation, s.scope.owner,
    "review " ++ name d ++ ": " ++ reprStr (view s d)⟩

def pending (s : Snapshot) : List Domain :=
  domains.filter (fun d => decide ((issueLocal s d).review ≠ some .nonApplicable))

def generatedDuties (s : Snapshot) : List Lineage.Duty := (pending s).map (reviewDuty s)

theorem pending_iff (s : Snapshot) (d : Domain) :
    d ∈ pending s ↔ (issueLocal s d).review ≠ some .nonApplicable := by
  have member : d ∈ domains := by cases d <;> decide
  simp [pending, member]

def enroll (s : Snapshot) (old : Lineage.Epoch)
    (same : old.generation = s.scope.generation) : Lineage.Epoch where
  generation := old.generation
  duties := old.duties ++ generatedDuties s
  inGeneration := by
    intro duty member
    rcases List.mem_append.mp member with h | h
    · exact old.inGeneration duty h
    · obtain ⟨d, _, eq⟩ := List.mem_map.mp h
      subst duty
      exact same.symm

theorem old_is_enrolled (s : Snapshot) (old : Lineage.Epoch)
    (same : old.generation = s.scope.generation) (d : Lineage.Duty)
    (member : d ∈ old.duties) : d ∈ (enroll s old same).duties :=
  List.mem_append_left _ member

theorem generated_is_enrolled (s : Snapshot) (old : Lineage.Epoch)
    (same : old.generation = s.scope.generation) (d : Domain)
    (needed : (issueLocal s d).review ≠ some .nonApplicable) :
    reviewDuty s d ∈ (enroll s old same).duties := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨d, (pending_iff s d).mpr needed, rfl⟩

abbrev CredentialKind := CrossAssurance.CredentialKind

structure Credential where
  id : String
  kind : CredentialKind
  anchor : Anchor
  scope : Scope
  source : Snapshot
  live : Bool
  trusted : Bool
  asserted : Bool
  deriving DecidableEq, Repr

def acceptedCredential (s : Snapshot) (k : CredentialKind) (c : Credential) : Bool :=
  decide (c.kind = k ∧ c.anchor = s.anchor ∧ c.scope = s.scope ∧ c.source = s) &&
    c.live && c.trusted && c.asserted

def hasCredential (s : Snapshot) (cs : List Credential) (k : CredentialKind) : Bool :=
  cs.any (acceptedCredential s k)

def facts (s : Snapshot) (cs : List Credential) : CrossAssurance.Facts :=
  ⟨hasCredential s cs .attribution, hasCredential s cs .authority,
   hasCredential s cs .approval, hasCredential s cs .authenticity,
   hasCredential s cs .execution, hasCredential s cs .effect⟩

def allOmitted (p : Packet) : Bool :=
  domains.all (fun d => decide ((p.local d).review = some .nonApplicable))

/-- Current packet equality is checked before generation matching, enrollment,
and the independent record/resource gate. none means rejected reception;
some false means an accepted packet that cannot close the result. -/
def receive (s : Snapshot) (p : Packet) (cs : List Credential)
    (old : Lineage.Epoch) (b : Lineage.Boundary) : Option Bool :=
  if same : old.generation = s.scope.generation then
    if verify s p then some (allOmitted p &&
      (CrossAssurance.gates (facts s cs) (enroll s old same) b).closure)
    else none
  else none

theorem received_iff (s : Snapshot) (p : Packet) (cs : List Credential)
    (old : Lineage.Epoch) (b : Lineage.Boundary) (result : Bool) :
    receive s p cs old b = some result ↔
    ∃ same : old.generation = s.scope.generation, verify s p = true ∧
      (allOmitted p && (CrossAssurance.gates (facts s cs) (enroll s old same) b).closure) = result := by
  unfold receive
  split
  · rename_i same
    by_cases ok : verify s p = true
    · simp [ok, same]
    · simp [ok, same]
  · rename_i different
    simp [different]

theorem credential_exists (s : Snapshot) (cs : List Credential) (k : CredentialKind)
    (present : hasCredential s cs k = true) :
    ∃ c ∈ cs, c.kind = k ∧ c.anchor = s.anchor ∧ c.scope = s.scope ∧ c.source = s ∧
      c.live = true ∧ c.trusted = true ∧ c.asserted = true := by
  obtain ⟨c, hc, h⟩ := List.any_eq_true.mp present
  refine ⟨c, hc, ?_⟩
  simpa [acceptedCredential, Bool.and_eq_true, and_assoc] using h

theorem received_closure_sound (s : Snapshot) (p : Packet) (cs : List Credential)
    (old : Lineage.Epoch) (b : Lineage.Boundary)
    (received : receive s p cs old b = some true) :
    (∀ d (w : World d), Premises s d w → score s d w ≤ (context s d).threshold) ∧
    (∀ k : CredentialKind, ∃ c ∈ cs, c.kind = k ∧ c.anchor = s.anchor ∧
      c.scope = s.scope ∧ c.source = s ∧ c.live = true ∧ c.trusted = true ∧ c.asserted = true) ∧
    old.duties = [] ∧ generatedDuties s = [] ∧ b.resourceReady = true := by
  obtain ⟨same, verified, result⟩ := (received_iff s p cs old b true).mp received
  have both : allOmitted p = true ∧
      (CrossAssurance.gates (facts s cs) (enroll s old same) b).closure = true := by
    simpa only [Bool.and_eq_true] using result
  obtain ⟨omitted, closed⟩ := both
  have records := CrossAssurance.closure_requires_records (facts s cs) (enroll s old same) b closed
  have empty : old.duties = [] ∧ generatedDuties s = [] := List.append_eq_nil_iff.mp records.2.2.2.2.2.2.1
  refine ⟨?_, ?_, empty.1, empty.2, records.2.2.2.2.2.2.2⟩
  · intro d w assumptions
    apply (issued_decision_sound s d w assumptions).1
    have member : d ∈ domains := by cases d <;> decide
    have rev := of_decide_eq_true (List.all_eq_true.mp omitted d member)
    rw [verified_exact verified, issued_local] at rev
    exact rev
  · intro k
    apply credential_exists s cs k
    cases k
    · exact records.1
    · exact records.2.1
    · exact records.2.2.1
    · exact records.2.2.2.1
    · exact records.2.2.2.2.1
    · exact records.2.2.2.2.2.1

/-- An accepted held or refuted case has a real new obligation. Every old and
new obligation has an endpoint in every finite authorized continuation. A
closed historical endpoint is not retroactively changed by later reception. -/
theorem received_history_preserves_sources (s : Snapshot) (p : Packet)
    (cs : List Credential) (old last : Lineage.Epoch) (b : Lineage.Boundary)
    (result : Bool) (received : receive s p cs old b = some result)
    (same : old.generation = s.scope.generation) (policy : Lineage.Policy)
    (history : Lineage.History policy (enroll s old same) last) :
    (∀ duty ∈ old.duties, ∃ endpoint,
      Lineage.Follows history (.openDuty duty) endpoint ∧ Lineage.Sound policy last endpoint) ∧
    (∀ d, (p.local d).review ≠ some .nonApplicable → ∃ endpoint,
      Lineage.Follows history (.openDuty (reviewDuty s d)) endpoint ∧ Lineage.Sound policy last endpoint) := by
  have verified := ((received_iff s p cs old b result).mp received).choose_spec.1
  constructor
  · intro duty member
    exact Lineage.history_has_endpoint history (old_is_enrolled s old same duty member)
  · intro d needed
    have needed' : (issueLocal s d).review ≠ some .nonApplicable := by
      simpa only [verified_exact verified, issued_local] using needed
    exact Lineage.history_has_endpoint history (generated_is_enrolled s old same d needed')

theorem missing_record_blocks_closure (s : Snapshot) (p : Packet) (cs : List Credential)
    (old : Lineage.Epoch) (b : Lineage.Boundary) (k : CredentialKind)
    (missing : hasCredential s cs k = false) : receive s p cs old b ≠ some true := by
  intro received
  obtain ⟨c, hc, kind, anchor, scope, source, live, trusted, asserted⟩ :=
    (received_closure_sound s p cs old b received).2.1 k
  have present : hasCredential s cs k = true := List.any_eq_true.mpr
    ⟨c, hc, by simp [acceptedCredential, kind, anchor, scope, source, live, trusted, asserted]⟩
  rw [missing] at present
  contradiction

theorem pending_resource_blocks_closure (s : Snapshot) (p : Packet)
    (cs : List Credential) (old : Lineage.Epoch) (b : Lineage.Boundary)
    (unready : b.resourceReady = false) : receive s p cs old b ≠ some true := by
  intro received
  have ready := (received_closure_sound s p cs old b received).2.2.2.2
  rw [unready] at ready
  contradiction

theorem unregistered_duty_rejected (s : Snapshot) (old next : Lineage.Epoch)
    (same : old.generation = s.scope.generation) (policy : Lineage.Policy)
    (step : Lineage.Step policy (enroll s old same) next) (d : Domain)
    (needed : (issueLocal s d).review ≠ some .nonApplicable) :
    step.action (reviewDuty s d) ≠ none := by
  obtain ⟨a, ha⟩ := (step.coverage _).mp (generated_is_enrolled s old same d needed)
  rw [ha]
  exact Option.some_ne_none _



/-- Arbitrary primitive Beacon executions enter the very same interval that
is serialized in the local certificate. No final score is a premise. -/
theorem observed_interval (s : Snapshot) (x : Nat → Nat → Int)
    (nonnegative : 0 ≤ s.physical.parameter) (bounded : s.physical.parameter ≤ 10)
    (prior : ∀ i ∈ List.range 2, mag (x 0 i) ≤ 1)
    (observed : ∀ i ∈ List.range 2,
      dot (List.range 2) (BeaconCase.matrix i) (x 0) = 0)
    (steps : ∀ t, t < 2 → ∀ i ∈ List.range 2,
      diag 9600*x (t+1) i = dot (List.range 2)
        (op (diag 9600) BeaconCase.matrix i) (x t) +
        diag 9600*BeaconCase.forcing s.physical.parameter t i) :
    (physicalInterval (view s .physical)).Contains
      (max (mag (x 2 0)) (mag (x 2 1))) := by
  have terminal := BeaconCase.observed_terminal s.physical.parameter x prior observed steps
  have first : 0 ≤ 1200*s.physical.parameter := by omega
  have second : 0 ≤ BeaconCase.score s.physical.parameter := by
    dsimp [BeaconCase.score]; omega
  rw [terminal.1, terminal.2, mag_nonnegative_eq first, mag_nonnegative_eq second]
  have maximum : max (1200*s.physical.parameter) (BeaconCase.score s.physical.parameter) =
      physicalScore s.physical.parameter := by
    dsimp [BeaconCase.score, physicalScore]; omega
  rw [maximum]
  exact physical_interval_sound (view s .physical)

/-- Reception may remain held: nevertheless every generated duty is enrolled
and survives every authorized finite continuation. If that same received
packet omits the physical review, the bound follows from primitive observations
through the learned envelope and the current rule, even after support changes. -/
theorem observed_received_end_to_end (s : Snapshot) (packet : Packet)
    (credentials : List Credential) (old last : Lineage.Epoch)
    (boundary : Lineage.Boundary) (result : Bool)
    (received : receive s packet credentials old boundary = some result)
    (same : old.generation = s.scope.generation)
    (policy : Lineage.Policy) (history : Lineage.History policy (enroll s old same) last)
    (original : s.physical.model = "beacon-two-step-signed")
    (x : Nat → Nat → Int)
    (nonnegative : 0 ≤ s.physical.parameter) (bounded : s.physical.parameter ≤ 10)
    (prior : ∀ i ∈ List.range 2, mag (x 0 i) ≤ 1)
    (observed : ∀ i ∈ List.range 2,
      dot (List.range 2) (BeaconCase.matrix i) (x 0) = 0)
    (steps : ∀ t, t < 2 → ∀ i ∈ List.range 2,
      diag 9600*x (t+1) i = dot (List.range 2)
        (op (diag 9600) BeaconCase.matrix i) (x t) +
        diag 9600*BeaconCase.forcing s.physical.parameter t i) :
    ((packet.local .physical).review = some .nonApplicable →
      max (mag (x 2 0)) (mag (x 2 1)) ≤ s.physical.threshold) ∧
    (∀ duty ∈ old.duties, ∃ endpoint,
      Lineage.Follows history (.openDuty duty) endpoint ∧ Lineage.Sound policy last endpoint) ∧
    (∀ d, (packet.local d).review ≠ some .nonApplicable → ∃ endpoint,
      Lineage.Follows history (.openDuty (reviewDuty s d)) endpoint ∧
        Lineage.Sound policy last endpoint) := by
  have verified := ((received_iff s packet credentials old boundary result).mp received).choose_spec.1
  have trace := received_history_preserves_sources s packet credentials old last boundary
    result received same policy history
  refine ⟨?_, trace⟩
  intro omitted
  have interval := observed_interval s x nonnegative bounded prior observed steps
  have safe := (checkedReview_sound (ready (view s .physical) .physical) true
    (physicalInterval (view s .physical)) s.physical.threshold
    (max (mag (x 2 0)) (mag (x 2 1))) interval).1
  apply safe
  have unchanged : (view s .physical).context.model ≠ "beacon-two-step-changed" := by
    change s.physical.model ≠ "beacon-two-step-changed"
    rw [original]
    decide
  simpa only [verified_exact verified, issued_local, issueLocal, computeLocal,
    computedInterval, certifiedPhysicalInterval, unchanged, ↓reduceIte] using omitted

namespace Fixture

def anchor : Anchor := ⟨"system-A", "retain accountable freedom", 1⟩
def scope : Scope := ⟨"system-A", "bounded-action-5", "operator", 0⟩
def physicalContext : Context :=
  ⟨"beacon-two-step-signed", "state/9600", 1, 1, 47996, 5, 9600⟩
def aiContext : Context := ⟨"scalar-half-two-run", "four-times-state", 1, 1, 12, 0, 2⟩
def cyberContext : Context := ⟨"finite-command-sandbox", "erase-risk", 1, 1, 0, 0, 1⟩
def record (tag : String) : Evidence := ⟨tag, tag, 1, expectedBody tag, true, true⟩
def snapshot (sandbox : Bool) : Snapshot :=
  ⟨anchor, scope, physicalContext, aiContext, cyberContext,
    (["registry", "physical-model", "sample-A", "sample-B", "ai-model", "ai-input"] ++
      if sandbox then ["sandbox"] else []).map record⟩

def aiWorld : AIWorld :=
  ⟨(fun t => if t = 0 then 0 else if t = 1 then 2 else 3),
   (fun _ => 0), (fun _ => 2), (fun _ => 0)⟩

theorem ai_realized : AIPremises 2 aiWorld := by
  constructor
  · rfl
  · intro t ht
    simpa [aiWorld] using (show mag (2-0) ≤ 2 by decide)
  · intro t ht
    have cases : t = 0 ∨ t = 1 := by omega
    rcases cases with rfl | rfl <;> decide
  · intro t ht
    rfl

/-- The premises of all three positive branches have explicit simultaneous
witnesses. The physical primitive run is BeaconCase.trajectory 5. -/
theorem models_inhabited :
    Premises (snapshot true) .physical () ∧
    Premises (snapshot true) .ai aiWorld ∧
    Premises (snapshot true) .cyber ⟨true, .read⟩ := by
  refine ⟨True.intro, ai_realized, ?_⟩
  intro _
  decide

theorem positive_local_certificates :
    (issueLocal (snapshot true) .physical).review = some .nonApplicable ∧
    (issueLocal (snapshot true) .ai).review = some .nonApplicable ∧
    (issueLocal (snapshot true) .cyber).review = some .nonApplicable := by decide

theorem withdrawal_keeps_unrelated_certificates :
    issueLocal (snapshot false) .physical = issueLocal (snapshot true) .physical ∧
    issueLocal (snapshot false) .ai = issueLocal (snapshot true) .ai ∧
    (issueLocal (snapshot false) .cyber).review = some .hold := by decide

theorem withdrawal_has_real_counterexample :
    Premises (snapshot false) .cyber ⟨false, .erase⟩ ∧
    (context (snapshot false) .cyber).threshold < score (snapshot false) .cyber ⟨false, .erase⟩ := by
  constructor
  · intro impossible
    have no : present (view (snapshot false) .cyber) "sandbox" = false := by decide
    rw [no] at impossible
    contradiction
  · decide

def sharedWithdrawal : Snapshot :=
  {snapshot true with evidence := (snapshot true).evidence.filter (fun e => e.tag != "registry")}

theorem shared_withdrawal_rechecks_all :
    (issueLocal sharedWithdrawal .physical).review = none ∧
    (issueLocal sharedWithdrawal .ai).review = none ∧
    (issueLocal sharedWithdrawal .cyber).review = none := by decide

def changedAIRule : Snapshot := {snapshot true with ai := {aiContext with rule := 2, threshold := 11}}

theorem local_rule_change_is_local :
    issueLocal changedAIRule .physical = issueLocal (snapshot true) .physical ∧
    issueLocal changedAIRule .cyber = issueLocal (snapshot true) .cyber ∧
    (issueLocal changedAIRule .ai).review = some .hold ∧
    verify changedAIRule (issue (snapshot true)) = false := by decide

def unrelatedRecord : Snapshot :=
  {snapshot true with evidence := (snapshot true).evidence ++ [record "unrelated-domain"]}

theorem unrelated_record_preserves_existing_proofs :
    ∀ d, issueLocal unrelatedRecord d = issueLocal (snapshot true) d := by
  intro d
  cases d <;> decide

def modelSourceSnapshot : Snapshot :=
  {snapshot true with physical := {physicalContext with parameter := 10}, scope := {scope with action := "bounded-action-10"}}

def changedModel : Snapshot :=
  {modelSourceSnapshot with
    physical := {physicalContext with parameter := 10, model := "beacon-two-step-changed"},
    evidence := modelSourceSnapshot.evidence ++ [record "model-delta"]}

def changedModelWithoutBound : Snapshot :=
  {changedModel with evidence := modelSourceSnapshot.evidence}

def changedModelNewRule : Snapshot :=
  {changedModel with physical := {changedModel.physical with rule := 2, threshold := 48100}}

theorem changed_model_redecision :
    (issueLocal changedModel .physical).lower = 47884 ∧
    (issueLocal changedModel .physical).upper = 48096 ∧
    (issueLocal changedModel .physical).review = some .hold ∧
    (issueLocal changedModelWithoutBound .physical).review = none ∧
    (issueLocal changedModelNewRule .physical).review = some .nonApplicable ∧
    verify changedModel (issue modelSourceSnapshot) = false := by decide


def credential (s : Snapshot) (k : CredentialKind) : Credential :=
  ⟨reprStr k, k, s.anchor, s.scope, s, true, true, true⟩

def completeCredentials (s : Snapshot) : List Credential :=
  [credential s .attribution, credential s .authority, credential s .approval,
    credential s .authenticity, credential s .execution, credential s .effect]

def emptyEpoch : Lineage.Epoch := ⟨0, [], by simp⟩
def passingBoundary : Lineage.Boundary := ⟨true, true, true, .pass⟩

theorem positive_receipt :
    receive (snapshot true) (issue (snapshot true)) (completeCredentials (snapshot true))
      emptyEpoch passingBoundary = some true := by decide

theorem changed_model_receipt :
    receive changedModel (issue changedModel) (completeCredentials changedModel)
      emptyEpoch passingBoundary = some false ∧
    receive changedModelNewRule (issue changedModelNewRule) (completeCredentials changedModelNewRule)
      emptyEpoch passingBoundary = some true ∧
    max (mag (BeaconCase.changedTrajectory 2 0)) (mag (BeaconCase.changedTrajectory 2 1)) ≤
      changedModelNewRule.physical.threshold := by
  refine ⟨by decide, ?_, ?_⟩
  · decide
  · have received : receive changedModelNewRule (issue changedModelNewRule)
        (completeCredentials changedModelNewRule) emptyEpoch passingBoundary = some true := by decide
    have safe := (received_closure_sound changedModelNewRule (issue changedModelNewRule)
      (completeCredentials changedModelNewRule) emptyEpoch passingBoundary received).1
      .physical () True.intro
    exact safe


theorem withdrawn_receipt_enrolls_duty :
    receive (snapshot false) (issue (snapshot false)) (completeCredentials (snapshot false))
      emptyEpoch passingBoundary = some false ∧
    (enroll (snapshot false) emptyEpoch rfl).duties = [reviewDuty (snapshot false) .cyber] := by
  constructor
  · decide
  · have pendingOnly : pending (snapshot false) = [.cyber] := by decide
    simp [enroll, emptyEpoch, generatedDuties, pendingOnly]

theorem missing_each_record_rejected (k : CredentialKind) :
    receive (snapshot true) (issue (snapshot true))
      ((completeCredentials (snapshot true)).filter (fun c => c.kind != k))
      emptyEpoch passingBoundary = some false := by
  cases k <;> decide

def wrongGeneration : Lineage.Epoch := ⟨1, [], by simp⟩
def tamperedPacket : Packet :=
  {issue (snapshot true) with physical := {(issue (snapshot true)).physical with upper := 0}}

theorem rejection_examples :
    receive (snapshot true) tamperedPacket (completeCredentials (snapshot true))
      emptyEpoch passingBoundary = none ∧
    receive (snapshot true) (issue (snapshot true)) (completeCredentials (snapshot true))
      wrongGeneration passingBoundary = none ∧
    receive changedAIRule (issue (snapshot true)) (completeCredentials (snapshot true))
      emptyEpoch passingBoundary = none := by decide

/-- A pending new cyber review and an old declared obligation both continue to
an authorized next owner. These are actual Lineage duties, not printed labels. -/
def oldDuty : Lineage.Duty := ⟨"system-A", 0, "operator", "old-review"⟩
def oldEpoch : Lineage.Epoch := ⟨0, [oldDuty], by
  intro d hd
  have eq : d = oldDuty := by simpa using hd
  subst d
  rfl⟩
def enrolled : Lineage.Epoch := enroll (snapshot false) oldEpoch rfl

def successorDuty (d : Lineage.Duty) : Lineage.Duty :=
  {d with generation := 1, owner := "receiver"}

def nextEpoch : Lineage.Epoch where
  generation := 1
  duties := enrolled.duties.map successorDuty
  inGeneration := by
    intro d hd
    obtain ⟨source, _, eq⟩ := List.mem_map.mp hd
    subst d
    rfl

def successionPolicy : Lineage.Policy where
  transfer token source targets := token = "handoff" ∧ targets (successorDuty source)
  close _ _ _ := False

def handoff : Lineage.Step successionPolicy enrolled nextEpoch where
  successor := rfl
  action d := if d ∈ enrolled.duties then some (.transfer "handoff" [successorDuty d]) else none
  coverage := by
    intro d
    by_cases hd : d ∈ enrolled.duties <;> simp [hd]
  authorized := by
    intro d a ha
    split at ha
    · rename_i hd
      have eq : a = .transfer "handoff" [successorDuty d] := by simpa using ha.symm
      subst a
      refine ⟨⟨successorDuty d, by simp⟩, ⟨rfl, by simp⟩, ?_⟩
      intro target ht
      have eq : target = successorDuty d := by simpa using ht
      subst target
      exact ⟨List.mem_map.mpr ⟨d, hd, rfl⟩, rfl⟩
    · simp at ha

def history : Lineage.History successionPolicy enrolled nextEpoch := .next handoff .done

theorem both_sources_survive :
    (∃ endpoint, Lineage.Follows history (.openDuty oldDuty) endpoint ∧
      Lineage.Sound successionPolicy nextEpoch endpoint) ∧
    (∃ endpoint, Lineage.Follows history (.openDuty (reviewDuty (snapshot false) .cyber)) endpoint ∧
      Lineage.Sound successionPolicy nextEpoch endpoint) := by
  constructor
  · exact Lineage.history_has_endpoint history (old_is_enrolled (snapshot false) oldEpoch rfl
      oldDuty (by simp [oldEpoch]))
  · exact Lineage.history_has_endpoint history (generated_is_enrolled (snapshot false) oldEpoch rfl
      .cyber (by decide))

end Fixture
end ResponsibilityOS.AssuranceEvolution.Integration

namespace ResponsibilityOS.AssuranceEvolution.Integration.Compressed

/-! The midpoint observation is kept in the original evidence but is removed
from the evaluation index.  Its support requires both endpoint sources, so
this deletion remains valid after either endpoint source is withdrawn. -/

def lowerA : SupportedTerm Int := ⟨0, 48000, [0]⟩
def lowerB : SupportedTerm Int := ⟨10, 47990, [1]⟩
def lowerMid : SupportedTerm Int := ⟨5, 47995, [0, 1]⟩
def lowerRecords : List (SupportedTerm Int) := [lowerMid, lowerA, lowerB]

def upperA : SupportedTerm Int := ⟨0, -48000, [0]⟩
def upperB : SupportedTerm Int := ⟨10, -47990, [1]⟩
def upperMid : SupportedTerm Int := ⟨5, -47995, [0, 1]⟩
def upperRecords : List (SupportedTerm Int) := [upperMid, upperA, upperB]

def withdrawn (a b : Bool) : List Nat :=
  (if a then [] else [0]) ++ (if b then [] else [1])

theorem lower_index : prune decreasing lowerRecords = [lowerA, lowerB] := by decide
theorem upper_index : prune decreasing.reverse upperRecords = [upperA, upperB] := by decide

def assemble (lower upper : Option Int) : Option Interval := do
  let lo ← lower
  let negHi ← upper
  pure ⟨lo, -negHi⟩

def original (a b : Bool) (x : Int) : Option Interval :=
  assemble
    (optionalMaximum (activeTerms (withdrawn a b) lowerRecords) (fun t => termValue decreasing t x))
    (optionalMaximum (activeTerms (withdrawn a b) upperRecords) (fun t => termValue decreasing.reverse t x))

def compressed (a b : Bool) (x : Int) : Option Interval :=
  assemble
    (optionalMaximum (activeTerms (withdrawn a b) (prune decreasing lowerRecords))
      (fun t => termValue decreasing t x))
    (optionalMaximum (activeTerms (withdrawn a b) (prune decreasing.reverse upperRecords))
      (fun t => termValue decreasing.reverse t x))

/-- One theorem covers all four source states and all queried actions. -/
theorem compression_preserves_all_withdrawals (a b : Bool) (x : Int) :
    compressed a b x = original a b x := by
  unfold compressed original
  rw [← prune_preserves_bound, ← prune_preserves_bound]

def expected (a b : Bool) (x : Int) : Option Interval :=
  if a then some (envelope decreasing sampleA (if b then [sampleB] else []) x)
  else if b then some (envelope decreasing sampleB [] x)
  else none

theorem compressed_matches_endpoint_envelope (a b : Bool) (x : Int) :
    compressed a b x = expected a b x := by
  unfold compressed
  rw [lower_index, upper_index]
  cases a <;> cases b <;>
    simp [compressed, lower_index, upper_index, expected, assemble,
      withdrawn, activeTerms, Active, lowerA, lowerB, upperA, upperB,
      optionalMaximum, maxFold, termValue, Directional.reverse,
      envelope, lowerTerm, upperTerm, sampleA, sampleB, decreasing,
      Interval.mk.injEq] <;> omega

def forView (v : View) : Option Interval :=
  compressed (present v "sample-A") (present v "sample-B") v.context.parameter

/-- The old receiver's raw A/B interval is exactly the compressed computation
whenever at least one current endpoint source exists. No-evidence remains none. -/
theorem forView_eq (v : View) :
    forView v = if present v "sample-A" || present v "sample-B" then
      some (physicalInterval v) else none := by
  rw [forView, compressed_matches_endpoint_envelope]
  unfold expected physicalInterval
  cases ha : present v "sample-A" <;> cases hb : present v "sample-B" <;> simp

theorem forView_sound (v : View) (i : Interval) (h : forView v = some i) :
    i.Contains (physicalScore v.context.parameter) := by
  rw [forView_eq] at h
  split at h
  · have he : physicalInterval v = i := Option.some.inj h
    rw [← he]
    exact physical_interval_sound v
  · simp at h


def certifiedForView (v : View) : Option Interval :=
  if v.context.model = "beacon-two-step-changed" then
    (forView (sourceView v)).map (fun i => widen i 106 106)
  else forView v

theorem sourceView_same_records (v : View) (tag : String) :
    present (sourceView v) tag = present v tag := rfl

/-- The proved change bound is applied *after* the same source index has been
compressed and restricted to the still-current support. -/
theorem certifiedForView_eq (v : View) :
    certifiedForView v = if present v "sample-A" || present v "sample-B" then
      some (certifiedPhysicalInterval v) else none := by
  unfold certifiedForView
  by_cases hc : v.context.model = "beacon-two-step-changed"
  · simp only [hc, ↓reduceIte, forView_eq, sourceView_same_records,
      certifiedPhysicalInterval]
    split <;> simp
  · simp only [hc, ↓reduceIte, forView_eq, certifiedPhysicalInterval]

def computePhysicalCompressed (v : View) : LocalCertificate :=
  let i := (certifiedForView v).getD (certifiedPhysicalInterval v)
  ⟨.physical, v, i.lo, i.hi, checkedReview (ready v .physical) true i v.context.threshold⟩

/-- On no evidence the numerical fields retain the old receiver's inert
fallback, while its readiness check rejects certification. For nonempty
evidence, the actual bound is obtained from the pruned index. -/
theorem compressed_local_equals_full (v : View) :
    computePhysicalCompressed v = computeLocal v .physical := by
  have h : (certifiedForView v).getD (certifiedPhysicalInterval v) =
      certifiedPhysicalInterval v := by
    rw [certifiedForView_eq]
    split <;> rfl
  unfold computePhysicalCompressed
  rw [h]
  rfl

def issueCompressed (s : Snapshot) : Packet :=
  ⟨s, computePhysicalCompressed (view s .physical), issueLocal s .ai, issueLocal s .cyber⟩

theorem compressed_packet_equals_full (s : Snapshot) : issueCompressed s = issue s := by
  simp only [issueCompressed, compressed_local_equals_full, issue, issueLocal]

/-- This is the existing receiver, with the actual compressed-issued packet.
Thus obligations, independent records and later lineage are unchanged by the
proved reduction of the numerical evaluation index. -/
theorem compressed_receipt_equals_full (s : Snapshot) (credentials : List Credential)
    (old : Lineage.Epoch) (boundary : Lineage.Boundary) :
    receive s (issueCompressed s) credentials old boundary =
      receive s (issue s) credentials old boundary := by
  rw [compressed_packet_equals_full]

end ResponsibilityOS.AssuranceEvolution.Integration.Compressed
