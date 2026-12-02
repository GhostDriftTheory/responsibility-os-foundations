import ResponsibilityOS.BeaconEvidence

/-! Independent interval proof for the four-pulse rational model.
    The component boxes are the authoritative finite input; the unrounded
    matrix and state may each use an arbitrary positive denominator. -/

namespace ResponsibilityOS.FourPulseRecovery
open ResponsibilityOS.BeaconEvidence

abbrev Index := Fin 4

def bounds (i j : Index) : Nat × Nat :=
  kernelTable.getD ((i.val-j.val)+(j.val-i.val)) (0,0)

private def others : Index → List Index
  | 0 => [1,2,3]
  | 1 => [0,2,3]
  | 2 => [0,1,3]
  | 3 => [0,1,2]

private def terms (A : Index → Index → Int) (x : Index → Int) (i : Index) :=
  (others i).map fun j => (A i j, x j)

/-- Numerator of a row of Ax, diagonal plus all three distinct other entries. -/
def observation (A : Index → Index → Int) (x : Index → Int) (i : Index) : Int :=
  A i i * x i + mixedSum (terms A x i)

def measurement : Index → Int
  | 0 => 10000000000000
  | 1 => 20000000000000
  | 2 => -5000000000000
  | 3 => 0

private theorem magnitude_le (z : Int) (n : Nat) (bounds : -(n : Int) ≤ z ∧ z ≤ (n : Int)) :
    z.natAbs ≤ n := by
  have h := Int.natAbs_eq z
  omega

private theorem peak_exists (x : Index → Int) :
    ∃ i : Index, ∀ j : Index, (x j).natAbs ≤ (x i).natAbs := by
  let bigger (a b : Index) := if (x a).natAbs ≤ (x b).natAbs then b else a
  have both (a b : Index) :
      (x a).natAbs ≤ (x (bigger a b)).natAbs ∧ (x b).natAbs ≤ (x (bigger a b)).natAbs := by
    unfold bigger
    split <;> omega
  refine ⟨bigger (bigger 0 1) (bigger 2 3), ?_⟩
  intro j
  have h01 := both 0 1
  have h23 := both 2 3
  have h := both (bigger 0 1) (bigger 2 3)
  have hcases := (by decide : ∀ k : Index, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) j
  rcases hcases with hj | hj | hj | hj <;> rw [hj]
  · exact Nat.le_trans h01.1 h.1
  · exact Nat.le_trans h01.2 h.1
  · exact Nat.le_trans h23.1 h.2
  · exact Nat.le_trans h23.2 h.2

private theorem weight_le (L : List (Int × Int)) (cap : Nat)
    (h : ∀ p ∈ L, Int.natAbs p.1 ≤ cap) : mixedWeight L ≤ L.length * cap := by
  induction L with
  | nil => simp [mixedWeight]
  | cons p rest ih =>
    obtain ⟨a,x⟩ := p
    have ha := h (a,x) (by simp)
    have hr := ih (fun p hp => h p (by simp [hp]))
    simp [mixedWeight, Nat.add_mul]
    omega

private theorem cancel_factor {f a b : Int} (pos : 0 < f)
    (h : f*a ≤ f*b) : a ≤ b :=
  Int.le_of_not_gt fun bad => Int.not_le_of_gt (Int.mul_lt_mul_of_pos_left bad pos) h

private theorem chain {a b c d e f : Int} (hd : 0 < d) (hb : 0 ≤ b) (hf : 0 ≤ f)
    (h1 : a*d ≤ b*c) (h2 : c*f ≤ d*e) : a*f ≤ b*e := by
  have u := Int.mul_le_mul_of_nonneg_right h1 hf
  have v := Int.mul_le_mul_of_nonneg_left h2 hb
  apply cancel_factor hd
  calc
    d*(a*f) = (a*d)*f := by simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ ≤ (b*c)*f := u
    _ = b*(c*f) := Int.mul_assoc _ _ _
    _ ≤ b*(d*e) := v
    _ = d*(b*e) := by simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-- Arbitrary positive matrix-scale refinement. If each true row entry belongs to its declared 10⁻¹⁴ box and all four
    observations meet the 1/1000 noise bound, the true first coefficient
    belongs to Python's exact interval. A/(10¹⁴*s) and x/d are rational data.
    No hypothesis on the recovered coefficient or inverse error is needed. -/
theorem from_rational_entry_boxes (s : Nat) (hs : 0 < s) (A : Index → Index → Int) (x : Index → Int) (d : Nat) (hd : 0 < d)
    (box : ∀ i j, ((bounds i j).1 : Int) * s ≤ A i j ∧ A i j ≤ ((bounds i j).2 : Int) * s)
    (noise : ∀ i, (measurement i - 100000000000)*((s*d:Nat):Int) ≤ observation A x i ∧
        observation A x i ≤ (measurement i + 100000000000)*((s*d:Nat):Int)) :
    lowerNum*(d:Int) ≤ intervalDen*x 0 ∧ intervalDen*x 0 ≤ upperNum*(d:Int) := by
  have tableD : ∀ i : Index, 16000000000000 ≤ (bounds i i).1 ∧
      (bounds i i).2 ≤ 22000000000000 := by decide
  have tableO : ∀ i j : Index, j ∈ others i → (bounds i j).2 ≤ 100000000000 := by decide
  have diag (i : Index) : 16000000000000*(s:Int) ≤ A i i ∧ A i i ≤ 22000000000000*(s:Int) := by
    have a := box i i
    have b := tableD i
    have lo := Nat.mul_le_mul_right s b.1
    have hi := Nat.mul_le_mul_right s b.2
    simp only [← Int.ofNat_mul] at a
    omega
  have weight (i : Index) : mixedWeight (terms A x i) ≤ 300000000000*s := by
    have len : (others i).length = 3 := (by decide : ∀ k : Index, (others k).length = 3) i
    have h := weight_le (terms A x i) (100000000000*s) (by
      intro p hp
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have e := box i j
      have u := Nat.mul_le_mul_right s (tableO i j hj)
      simp only [← Int.ofNat_mul] at e
      apply magnitude_le
      dsimp
      omega)
    simpa [terms, len, ← Nat.mul_assoc] using h
  obtain ⟨i, peak⟩ := peak_exists x
  have atPeak : ∀ p ∈ terms A x i, Int.natAbs p.2 ≤ (x i).natAbs := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    exact peak j
  have stable := peak_row_bound (A i i) (x i) (terms A x i) (15700000000000*s) atPeak (by
    have a := diag i
    have b := weight i
    have u := Int.le_natAbs (a := A i i)
    omega)
  change _ ≤ (observation A x i).natAbs at stable
  have m0 : ∀ k : Index, -20100000000000 ≤ measurement k - 100000000000 ∧
      measurement k + 100000000000 ≤ 20100000000000 := by decide
  have lo := Int.mul_le_mul_of_nonneg_right (m0 i).1 (show (0:Int) ≤ ((s*d:Nat):Int) by omega)
  have hi := Int.mul_le_mul_of_nonneg_right (m0 i).2 (show (0:Int) ≤ ((s*d:Nat):Int) by omega)
  have obsBound : (observation A x i).natAbs ≤ 20100000000000*(s*d) := by
    apply magnitude_le
    have hn := noise i
    simp only [Int.ofNat_mul]
    omega
  rw [Nat.mul_assoc] at stable
  have scaledPeak : s*(x i).natAbs ≤ 2*(s*d) := by omega
  have peakBound : (x i).natAbs ≤ 2*d := by
    apply Nat.le_of_mul_le_mul_left _ hs
    simpa [Nat.mul_left_comm, Nat.mul_assoc] using scaledPeak
  have off := mixedSum_bound (terms A x 0) (2*d) (by
    intro p hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    exact Nat.le_trans (peak j) peakBound)
  have mixB := Nat.le_trans off (Nat.mul_le_mul_right (2*d) (weight 0))
  rw [Nat.mul_assoc, Nat.mul_left_comm s 2, ← Nat.mul_assoc] at mixB
  have mag := Int.natAbs_eq (mixedSum (terms A x 0))
  have obs := noise 0
  change 9900000000000*((s*d:Nat):Int) ≤ A 0 0*x 0 + mixedSum (terms A x 0) ∧
    A 0 0*x 0 + mixedSum (terms A x 0) ≤ 10100000000000*((s*d:Nat):Int) at obs
  have sdpos : 0 < s*d := Nat.mul_pos hs hd
  have pos : 0 ≤ x 0 := by
    apply Int.le_of_not_gt
    intro neg
    have h := Int.mul_nonpos_of_nonneg_of_nonpos (a := A 0 0) (b := x 0)
      (by have := diag 0; omega) (by omega)
    omega
  have high := Int.mul_le_mul_of_nonneg_right (diag 0).2 pos
  have low := Int.mul_le_mul_of_nonneg_right (diag 0).1 pos
  rw [Int.mul_assoc] at high low
  have sd : ((s*d:Nat):Int) = (s:Int)*d := Int.ofNat_mul _ _
  rw [sd] at obs
  have magB : (mixedSum (terms A x 0)).natAbs ≤ 600000000000*(s*d) := mixB
  have B : ((mixedSum (terms A x 0)).natAbs : Int) ≤ 600000000000*((s:Int)*d) := by
    rw [← sd]
    omega
  have loScaled : 2*((s:Int)*d) ≤ 5*((s:Int)*x 0) := by omega
  have hiScaled : 10*((s:Int)*x 0) ≤ 7*((s:Int)*d) := by omega
  have spos : (0:Int) < s := by omega
  rw [Int.mul_left_comm 2, Int.mul_left_comm 5] at loScaled
  rw [Int.mul_left_comm 10, Int.mul_left_comm 7] at hiScaled
  have coarseLo := cancel_factor spos loScaled
  have coarseHi := cancel_factor spos hiScaled
  constructor
  · exact chain (d := 5) (c := 2) (by decide) (by decide) (by omega) (by decide) coarseLo
  · have hh := chain (a := x 0) (b := (d:Int)) (c := 7) (d := 10)
      (e := upperNum) (f := intervalDen) (by decide) (by omega) (by decide)
      (by simpa [Int.mul_comm] using coarseHi) (by decide)
    simpa [Int.mul_comm] using hh

/-- If each true row entry belongs to its declared 10⁻¹⁴ box and all four
    observations meet the 1/1000 noise bound, the true first coefficient
    belongs to Python's exact interval. A/10¹⁴ and x/d are rational data.
    No hypothesis on the recovered coefficient or inverse error is needed. -/
theorem from_entry_boxes (A : Index → Index → Int) (x : Index → Int) (d : Nat) (hd : 0 < d)
    (box : ∀ i j, (bounds i j).1 ≤ A i j ∧ A i j ≤ ((bounds i j).2 : Int))
    (noise : ∀ i, (measurement i - 100000000000)*(d:Int) ≤ observation A x i ∧
        observation A x i ≤ (measurement i + 100000000000)*(d:Int)) :
    lowerNum*(d:Int) ≤ intervalDen*x 0 ∧ intervalDen*x 0 ≤ upperNum*(d:Int) := by
  apply from_rational_entry_boxes 1 (by decide) A x d hd
  · simpa using box
  · simpa using noise

end ResponsibilityOS.FourPulseRecovery
