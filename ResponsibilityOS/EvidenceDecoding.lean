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

/-! ## Finite observation choice at a fixed boundary (§4.3) -/

/-- Cost is measured in units specified by the application. Only candidates
whose certificate actually passes the fixed check participate. Ties use input order. -/
def cheapestChecked (menu : List α) (accept : α → Bool) (cost : α → Nat) : Option α := do
  let eligible := menu.filter accept
  let price ← (eligible.map cost).min?
  eligible.find? (fun c => decide (cost c = price))

theorem cheapestChecked_spec {menu : List α} {accept : α → Bool} {cost : α → Nat} {a : α}
    (h : cheapestChecked menu accept cost = some a) :
    a ∈ menu ∧ accept a ∧ ∀ b ∈ menu, accept b → cost a ≤ cost b := by
  cases m : ((menu.filter accept).map cost).min? with
  | none => simp [cheapestChecked, m] at h
  | some price =>
    simp only [cheapestChecked, m, Option.bind_some] at h
    have ha := List.mem_filter.mp (List.mem_of_find?_eq_some h)
    have hp := List.find?_some (p := fun c => decide (cost c = price)) h
    simp only [decide_eq_true_eq] at hp
    refine ⟨ha.1, ha.2, fun b hb hb' => ?_⟩
    rw [hp]
    exact (List.min?_eq_some_iff'.mp m).2 _ (List.mem_map.mpr
      ⟨b, List.mem_filter.mpr ⟨hb, hb'⟩, rfl⟩)

theorem cheapestChecked_none_iff (menu : List α) (accept : α → Bool) (cost : α → Nat) :
    cheapestChecked menu accept cost = none ↔ ∀ a ∈ menu, ¬ accept a := by
  cases m : ((menu.filter accept).map cost).min? with
  | none =>
    have empty := List.min?_eq_none_iff.mp m
    exact ⟨fun _ => List.filter_eq_nil_iff.mp (List.map_eq_nil_iff.mp empty),
      fun _ => by simp [cheapestChecked, m]⟩
  | some price =>
    obtain ⟨a, ha, hprice⟩ := List.mem_map.mp (List.min?_eq_some_iff'.mp m).1
    have hmem := List.mem_filter.mp ha
    constructor
    · intro h
      simp only [cheapestChecked, m, Option.bind_some] at h
      exact False.elim ((List.find?_eq_none.mp h a ha) (by simp [hprice]))
    · intro h
      exact False.elim (h a hmem.1 hmem.2)

/-- Canonical enumeration: each ordered pair of finite history indices occurs
once. A pair remains when both histories are possible and their answers differ. -/
private def pairs (n : Nat) : List (Fin n × Fin n) :=
  (List.ofFn (fun i : Fin n => i)).flatMap fun i =>
    List.ofFn (fun j : Fin n => (i, j))

private theorem mem_pairs (x y : Fin n) : (x,y) ∈ pairs n := by
  exact List.mem_flatMap.mpr ⟨x, List.mem_ofFn.mpr ⟨x, rfl⟩,
    List.mem_ofFn.mpr ⟨y, rfl⟩⟩

def reversalPairs [DecidableEq α] (live : Fin n → Bool) (q : Fin n → α) :=
  (pairs n).filter fun p => live p.1 && live p.2 && decide (q p.1 ≠ q p.2)

/-- The rank counts distinct ordered pairs, even when many histories have the
same answer. Distinct histories are indexed by their distinct finite IDs. -/
theorem reversalPairs_nodup [DecidableEq α] (live : Fin n → Bool) (q : Fin n → α) :
    (reversalPairs live q).Nodup := by
  have unique {β : Type} (f : Fin n → β) (inj : ∀ x y, f x = f y → x = y) :
      (List.ofFn f).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij eq
    simp only [List.getElem_ofFn] at eq
    have idx := congrArg Fin.val (inj _ _ eq)
    exact (Nat.ne_of_lt hij) idx
  have disjoint : (pairs n).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun i _ => unique _ (fun _ _ h => congrArg Prod.snd h), ?_⟩
    apply (unique (fun i => i) (fun _ _ e => e)).imp
    intro i j different x hx y hy e
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨b,rfl⟩ := List.mem_ofFn.mp hy
    exact different (congrArg Prod.fst e)
  exact disjoint.sublist List.filter_sublist

theorem mem_reversalPairs [DecidableEq α] {live : Fin n → Bool} {q : Fin n → α}
    (x y : Fin n) :
    (x,y) ∈ reversalPairs live q ↔ live x ∧ live y ∧ q x ≠ q y := by
  simp [reversalPairs, mem_pairs, and_assoc]

/-- An empty fiber also has zero pairs. Only a witness of inhabitation licenses
returning an answer. For a reachable fiber this is exactly decoder agreement. -/
theorem zero_reversals_iff [DecidableEq α] (live : Fin n → Bool) (q : Fin n → α) :
    (reversalPairs live q).length = 0 ↔ ∀ x y, live x → live y → q x = q y := by
  rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h x y hx hy
    apply Classical.byContradiction
    intro ne
    exact h (x,y) ((mem_reversalPairs x y).mpr ⟨hx,hy,ne⟩)
  · intro h ⟨x,y⟩ hm
    obtain ⟨hx,hy,ne⟩ := (mem_reversalPairs x y).mp hm
    exact ne (h x y hx hy)

/-- Specialize exactDecoder_iff to reachable finite fibers; none is mandatory
on an unreachable report even though its reversal rank is also zero. -/
theorem decoder_iff_zero_reversals {R α : Type} [DecidableEq α] (live : R → Fin n → Bool)
    (q : Fin n → α) :
    (∃ decode : Unit → Unit → R → Option α,
        (∀ c t x r, live r x = true → decode c t r = some (q x)) ∧
        (∀ c t r, (¬ ∃ x, live r x = true) → decode c t r = none)) ↔
      ∀ r, (reversalPairs (live r) q).length = 0 := by
  rw [exactDecoder_iff (fun (_ _ : Unit) (x : Fin n) (r : R) => live r x = true) (fun _ => q)]
  constructor
  · intro h r
    exact (zero_reversals_iff _ _).mpr (fun x y hx hy => h () () x y r hx hy)
  · intro h _ _ x y r hx hy
    exact (zero_reversals_iff _ _).mp (h r) x y hx hy

/-- A refinement only keeps survivors. A removed opposing pair supplies the
strict inequality needed for the termination argument. -/
theorem reversal_refinement [DecidableEq α] (old new : Fin n → Bool) (q : Fin n → α)
    (refines : ∀ i, new i → old i) :
    reversalPairs new q =
      (reversalPairs old q).filter (fun p => new p.1 && new p.2) := by
  unfold reversalPairs
  rw [List.filter_filter]
  congr 1
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro ⟨⟨hx,hy⟩,ne⟩
    exact ⟨⟨hx,hy⟩,⟨⟨refines _ hx,refines _ hy⟩,ne⟩⟩
  · exact fun ⟨h,_,ne⟩ => ⟨h,ne⟩

theorem eliminated_pair_lowers_rank [DecidableEq α] {old new : Fin n → Bool}
    {q : Fin n → α} (refines : ∀ i, new i → old i)
    (lost : ∃ p ∈ reversalPairs old q, p ∉ reversalPairs new q) :
    (reversalPairs new q).length < (reversalPairs old q).length := by
  rw [reversal_refinement old new q refines] at lost ⊢
  obtain ⟨p, hp, absent⟩ := lost
  exact List.length_filter_lt_length_iff_exists.mpr
    ⟨p, hp, fun alive => absent (List.mem_filter.mpr ⟨hp,alive⟩)⟩

/-- Holds for each allowed sequence of reports separately; a policy must ensure
progress for *every* possible next report while the rank is positive. -/
theorem stops_within_initial_rank (rank : Nat → Nat)
    (step : ∀ i, 0 < rank i → rank (i+1) < rank i) :
    ∃ i ≤ rank 0, rank i = 0 := by
  suffices bound : ∀ budget t, rank t ≤ budget → ∃ j ≤ budget, rank (t+j) = 0 by
    simpa using bound (rank 0) 0 (Nat.le_refl _)
  intro budget
  induction budget with
  | zero => intro t h; exact ⟨0, Nat.le_refl _, by simpa using Nat.le_zero.mp h⟩
  | succ k ih =>
    intro t h
    by_cases done : rank t = 0
    · exact ⟨0, Nat.zero_le _, by simpa using done⟩
    · have decrease := step t (by omega)
      obtain ⟨j,hj,stop⟩ := ih (t+1) (by omega)
      exact ⟨j+1, by omega, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using stop⟩

end ResponsibilityOS.EvidenceDecoding
