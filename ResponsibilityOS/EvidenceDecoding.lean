import Std

/-!
# Exact decisions from potentially ambiguous evidence

Report §§4.2 and 5.2. A context and withdrawal state are visible to the receiver.
The relation `reports` describes *joint* reports, allowing correlated observations.
The decoder returns `none` on unreachable reports. Existence of a decoder in
this theorem is classical; no algorithm for an arbitrary relation is inferred.
The four-key construction at the end is executable and uses units of 1/4.
-/

namespace ResponsibilityOS.EvidenceDecoding

/-- A correct decoder exists exactly when histories producing the same report give
the same answer, at each fixed observable context and withdrawal state. -/
theorem exactDecoder_iff
    {History Context Withdrawal Report Answer : Type}
    (reports : Context → Withdrawal → History → Report → Prop)
    (answer : Context → History → Answer) :
    (∃ decode : Context → Withdrawal → Report → Option Answer,
      (∀ c t x r, reports c t x r → decode c t r = some (answer c x)) ∧
      (∀ c t r, (¬ ∃ x, reports c t x r) → decode c t r = none)) ↔
    (∀ c t x y r, reports c t x r → reports c t y r → answer c x = answer c y) := by
  constructor
  · rintro ⟨decode, correct, _⟩ c t x y r hx hy
    exact Option.some.inj ((correct c t x r hx).symm.trans (correct c t y r hy))
  · intro consistent
    classical
    let decode := fun c t r =>
      if h : ∃ x, reports c t x r then some (answer c h.choose) else none
    refine ⟨decode, ?_, ?_⟩
    · intro c t x r hx
      have present : ∃ y, reports c t y r := ⟨x, hx⟩
      simpa only [decode, dif_pos present, Option.some.injEq] using
        consistent c t present.choose x r present.choose_spec hx
    · intro c t r absent
      simp [decode, absent]

/-- A receiver can distinguish an empty key from a nonempty one, and can ask
whether its attainable upper bound is at most any threshold (report §5.2).
The order may be any partial order; allowing queries at the two bounds suffices. -/
theorem upper_identifiable
    {α : Type} (le : α → α → Prop)
    (refl : ∀ a, le a a)
    (antisymm : ∀ a b, le a b → le b a → a = b)
    (u v : Option α)
    (empty_eq : (u = none) ↔ (v = none))
    (answers_eq : ∀ t, (∃ a, u = some a ∧ le a t) ↔
                         (∃ b, v = some b ∧ le b t)) : u = v := by
  cases u with
  | none => exact (empty_eq.mp rfl).symm
  | some a =>
    cases v with
    | none => exact empty_eq.mpr rfl
    | some b =>
      have hab := (answers_eq b).mpr ⟨b, rfl, refl b⟩
      have hba := (answers_eq a).mp ⟨a, rfl, refl a⟩
      simp only [Option.some.injEq, exists_eq_left'] at hab hba
      exact congrArg some (antisymm a b hab hba)

/-- After withdrawal, one receiver selects one key. A high right contribution
is 2 quarter-units; the threshold exceeds the known left load by one unit. -/
def singletonAnswer (left : Nat) (high : Bool) : Bool :=
  decide (left + (if high then 2 else 0) ≤ left + 1)

theorem singletonAnswer_eq (left : Nat) (high : Bool) :
    singletonAnswer left high = !high := by
  cases high <;> simp [singletonAnswer]

/-- Any summary that answers all single-key post-withdrawal queries separates
any two distinct right profiles, for any type of labelled keys. -/
theorem exactSingletonSummary_separates
    {Key Profile Code : Type}
    (encode : Profile → Code) (decode : Code → Key → Bool)
    (high : Profile → Key → Bool) (left : Key → Nat)
    (correct : ∀ p k, decode (encode p) k = singletonAnswer (left k) (high p k))
    {p q : Profile} (h : encode p = encode q) :
    high p = high q := by
  funext k
  have same := (correct p k).symm.trans
    ((congrArg (fun c => decode c k) h).trans (correct q k))
  simpa [singletonAnswer_eq] using same

/-- All labelled four-key profiles with exactly two high contributions. -/
inductive TwoHigh where
  | k01 | k02 | k03 | k12 | k13 | k23
  deriving DecidableEq, Repr

private def pairKeys : TwoHigh → Fin 4 × Fin 4
  | .k01 => (0, 1)
  | .k02 => (0, 2)
  | .k03 => (0, 3)
  | .k12 => (1, 2)
  | .k13 => (1, 3)
  | .k23 => (2, 3)

def highAt (p : TwoHigh) (k : Fin 4) : Bool :=
  decide (k = (pairKeys p).1 ∨ k = (pairKeys p).2)

private def cardinality4 (f : Fin 4 → Bool) : Nat :=
  (f 0).toNat + (f 1).toNat + (f 2).toNat + (f 3).toNat

private theorem four_ext {f g : Fin 4 → Bool}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) :
    f = g := by
  funext k
  have cases4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases cases4 k with h|h|h|h <;> subst k <;> assumption

/-- The six constructors are exhaustive for the fixed-weight profile family. -/
theorem profiles_complete (f : Fin 4 → Bool) (h : cardinality4 f = 2) :
    ∃ p : TwoHigh, highAt p = f := by
  generalize h0 : f 0 = a
  generalize h1 : f 1 = b
  generalize h2 : f 2 = c
  generalize h3 : f 3 = d
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [cardinality4, h0, h1, h2, h3] at h
  · exact ⟨.k23, four_ext h0.symm h1.symm h2.symm h3.symm⟩
  · exact ⟨.k13, four_ext h0.symm h1.symm h2.symm h3.symm⟩
  · exact ⟨.k12, four_ext h0.symm h1.symm h2.symm h3.symm⟩
  · exact ⟨.k03, four_ext h0.symm h1.symm h2.symm h3.symm⟩
  · exact ⟨.k02, four_ext h0.symm h1.symm h2.symm h3.symm⟩
  · exact ⟨.k01, four_ext h0.symm h1.symm h2.symm h3.symm⟩

theorem profiles_have_two (p : TwoHigh) : cardinality4 (highAt p) = 2 := by
  cases p <;> decide

private theorem highAt_separates (p q : TwoHigh)
    (h : ∀ k, highAt p k = highAt q k) : p = q := by
  have a := h 0
  have b := h 1
  have c := h 2
  cases p <;> cases q <;> simp_all [highAt, pairKeys]

/-- Five symbols already force a collision in a two-bit (four-word) alphabet. -/
private theorem collision5 :
    ∀ a b c d e : Fin 4,
      a = b ∨ a = c ∨ a = d ∨ a = e ∨ b = c ∨ b = d ∨ b = e ∨
      c = d ∨ c = e ∨ d = e := by decide

/-- No two-bit fixed-length summary can answer all four permitted queries. -/
theorem twoBits_insufficient (left : Fin 4 → Nat) :
    ¬ ∃ (encode : TwoHigh → Fin 4) (decode : Fin 4 → Fin 4 → Bool),
      ∀ p k, decode (encode p) k = singletonAnswer (left k) (highAt p k) := by
  rintro ⟨encode, decode, correct⟩
  have inj : ∀ {p q}, encode p = encode q → p = q := by
    intro p q h
    exact highAt_separates p q (congrFun
      (exactSingletonSummary_separates encode decode highAt left correct h))
  have h := collision5 (encode .k01) (encode .k02) (encode .k03) (encode .k12) (encode .k13)
  rcases h with h|h|h|h|h|h|h|h|h|h <;> cases inj h

def encodeThree : TwoHigh → Fin 8
  | .k01 => 0
  | .k02 => 1
  | .k03 => 2
  | .k12 => 3
  | .k13 => 4
  | .k23 => 5

/-- Values 6 and 7 are unused code words. -/
def decodeThree (word : Fin 8) : Option TwoHigh :=
  match word.val with
  | 0 => some .k01
  | 1 => some .k02
  | 2 => some .k03
  | 3 => some .k12
  | 4 => some .k13
  | 5 => some .k23
  | _ => none

theorem threeBits_suffice (p : TwoHigh) :
    decodeThree (encodeThree p) = some p := by cases p <;> rfl

end ResponsibilityOS.EvidenceDecoding
