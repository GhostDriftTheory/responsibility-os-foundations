import Std

/-!
# A row margin controls the quadratic form

The energy part of §3.2 uses symmetry in addition to the row margin. This file proves
the underlying quadratic-form inequality at every finite dimension for signed
integer matrices and vectors. Finite rational data can be put on common positive
denominators. No continuous integral or dynamical hypothesis is used here.
-/

namespace ResponsibilityOS.RowMargin

def total (indices : List ι) (f : ι → Int) : Int :=
  match indices with
  | [] => 0
  | i :: rest => f i + total rest f

def magnitude (a : Int) : Int := if 0 ≤ a then a else -a

private theorem square_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- Both signs of the coupling are allowed. The proof expands a nonnegative
weighted square of the sum or the difference of the two coordinates. -/
private theorem edge_bound (a x y : Int) :
    0 ≤ magnitude a * (x*x) + magnitude a * (y*y) + (a*(x*y) + a*(x*y)) := by
  by_cases h : 0 ≤ a
  · rw [magnitude, if_pos h]
    have bound := Int.mul_nonneg h (square_nonneg (x+y))
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      at bound ⊢
    omega
  · rw [magnitude, if_neg h]
    have bound := Int.mul_nonneg (show 0 ≤ -a by omega) (square_nonneg (x-y))
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_neg, Int.neg_mul, Int.mul_assoc,
      Int.mul_comm, Int.mul_left_comm] at bound ⊢
    omega

private theorem total_zero (is : List ι) : total is (fun _ => 0) = 0 := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [total, ih]

private theorem total_add (is : List ι) (f g : ι → Int) :
    total is (fun i => f i + g i) = total is f + total is g := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [total, ih]; omega

private theorem total_mul_left (is : List ι) (a : Int) (f : ι → Int) :
    total is (fun i => a * f i) = a * total is f := by
  induction is with
  | nil => simp [total]
  | cons i is ih => simp [total, ih, Int.mul_add]

private theorem total_mul_right (is : List ι) (a : Int) (f : ι → Int) :
    total is (fun i => f i * a) = total is f * a := by
  simpa only [Int.mul_comm] using total_mul_left is a f

private theorem total_mono (is : List ι) {f g : ι → Int}
    (h : ∀ i ∈ is, f i ≤ g i) : total is f ≤ total is g := by
  induction is with
  | nil => exact Int.le_refl _
  | cons i is ih =>
    exact Int.add_le_add (h i (by simp)) (ih (fun j hj => h j (.tail _ hj)))

private theorem total_congr (is : List ι) {f g : ι → Int}
    (h : ∀ i ∈ is, f i = g i) : total is f = total is g :=
  Int.le_antisymm (total_mono is (fun i hi => by rw [h i hi]; exact Int.le_refl _))
    (total_mono is (fun i hi => by rw [h i hi]; exact Int.le_refl _))

private theorem total_nonneg (is : List ι) {f : ι → Int}
    (h : ∀ i ∈ is, 0 ≤ f i) : 0 ≤ total is f := by
  rw [← total_zero is]
  exact total_mono is h

private theorem swap_totals (as : List α) (bs : List β) (f : α → β → Int) :
    total as (fun a => total bs (f a)) = total bs (fun b => total as (fun a => f a b)) := by
  induction as with
  | nil => simp [total, total_zero]
  | cons a as ih => simp only [total, total_add, ih]

def doubleTotal (is : List ι) (f : ι → ι → Int) : Int :=
  total is (fun i => total is (f i))

private theorem double_add (is : List ι) (f g : ι → ι → Int) :
    doubleTotal is (fun i j => f i j + g i j) = doubleTotal is f + doubleTotal is g := by
  simp only [doubleTotal, total_add]

/-- Write the matrix as a diagonal part plus a symmetric remainder. For the usual
row-dominance test the remainder has zero diagonal. Giving the signed diagonal
part a lower bound accounts for negative coupling and arbitrary signs of the state.
The conclusion is the quadratic-form estimate μ∑zᵢ² ≤ zᵀMz. -/
theorem quadratic_lower_bound (is : List ι) (diagonal : ι → Int)
    (off : ι → ι → Int) (z : ι → Int) (μ : Int)
    (symmetry : ∀ i ∈ is, ∀ j ∈ is, off i j = off j i)
    (margin : ∀ i ∈ is, μ + total is (fun j => magnitude (off i j)) ≤ diagonal i) :
    μ * total is (fun i => z i * z i) ≤
      total is (fun i => diagonal i * (z i * z i)) +
      doubleTotal is (fun i j => off i j * (z i * z j)) := by
  let a := fun i j => magnitude (off i j) * (z i * z i)
  let b := fun i j => magnitude (off i j) * (z j * z j)
  let c := fun i j => off i j * (z i * z j)
  have swap : doubleTotal is b = doubleTotal is a := by
    unfold doubleTotal
    rw [swap_totals is is b]
    apply total_congr is
    intro i hi
    apply total_congr is
    intro j hj
    simp only [a, b, symmetry j hj i hi]
  have pair : 0 ≤ doubleTotal is (fun i j => a i j + b i j + (c i j + c i j)) := by
    apply total_nonneg is
    intro i _
    apply total_nonneg is
    intro j _
    exact edge_bound (off i j) (z i) (z j)
  simp only [double_add, swap] at pair
  have summed : total is (fun i =>
      μ * (z i * z i) + total is (a i)) ≤ total is (fun i => diagonal i * (z i * z i)) := by
    apply total_mono is
    intro i hi
    have h := Int.mul_le_mul_of_nonneg_right (margin i hi) (square_nonneg (z i))
    simpa only [a, total_mul_right, Int.add_mul] using h
  rw [total_add, total_mul_left] at summed
  change μ * total is (fun i => z i * z i) + doubleTotal is a ≤ _ at summed
  change μ * total is (fun i => z i * z i) ≤ _ + doubleTotal is c
  omega

/-- Matrix-vector multiplication for the same diagonal and symmetric remainder. -/
def observe (is : List ι) (diagonal : ι → Int) (off : ι → ι → Int)
    (z : ι → Int) (i : ι) : Int :=
  diagonal i * z i + total is (fun j => off i j * z j)

private theorem quadratic_pairing (is : List ι) (diagonal : ι → Int)
    (off : ι → ι → Int) (z : ι → Int) :
    total is (fun i => z i * observe is diagonal off z i) =
    total is (fun i => diagonal i * (z i * z i)) +
    doubleTotal is (fun i j => off i j * (z i * z j)) := by
  unfold doubleTotal
  rw [← total_add]
  apply total_congr is
  intro i _
  unfold observe
  rw [Int.mul_add, ← total_mul_left]
  congr 1
  · simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  · apply total_congr is
    intro j _
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

private theorem total_sub (is : List ι) (f g : ι → Int) :
    total is (fun i => f i - g i) = total is f - total is g := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [total, ih]; omega

/-- Squared ℓ² observation bound for any finite list and nonnegative row margin.
Combining the quadratic-form bound with ∑(Mz - μz)² ≥ 0 avoids division or
square roots. The integer-grid conclusion is exact and includes the zero vector. -/
theorem squared_energy_lower_bound (is : List ι) (diagonal : ι → Int)
    (off : ι → ι → Int) (z : ι → Int) (μ : Int) (hμ : 0 ≤ μ)
    (symmetry : ∀ i ∈ is, ∀ j ∈ is, off i j = off j i)
    (margin : ∀ i ∈ is, μ + total is (fun j => magnitude (off i j)) ≤ diagonal i) :
    (μ*μ) * total is (fun i => z i * z i) ≤
      total is (fun i => let y := observe is diagonal off z i; y * y) := by
  let y := observe is diagonal off z
  have pairing : μ * total is (fun i => z i * z i) ≤ total is (fun i => z i * y i) := by
    simpa only [y, quadratic_pairing] using quadratic_lower_bound is diagonal off z μ symmetry margin
  have scaled := Int.mul_le_mul_of_nonneg_left pairing hμ
  rw [← Int.mul_assoc] at scaled
  have squareSum : 0 ≤ total is (fun i => (y i - μ * z i) * (y i - μ * z i)) :=
    total_nonneg is (fun i _ => square_nonneg _)
  have identity : total is (fun i => (y i - μ * z i) * (y i - μ * z i)) =
      total is (fun i => y i * y i) -
      (μ * total is (fun i => z i * y i) + μ * total is (fun i => z i * y i)) +
      (μ * μ) * total is (fun i => z i * z i) := by
    rw [← total_mul_left, ← total_mul_left, ← total_add, ← total_sub, ← total_add]
    apply total_congr is
    intro i _
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega
  rw [identity] at squareSum
  change _ ≤ total is (fun i => y i * y i)
  omega

/-- On a matrix grid of scale 6400·s, a diagonal lower bound of 1/100 means
64·s units; an off-diagonal row budget of 1/256 means 25·s units. This specializes
the energy bound to the margin 39/6400 in §3.2, conditional on these row estimates. -/
theorem uniform_pulse_energy (is : List ι) (diagonal : ι → Int)
    (off : ι → ι → Int) (z : ι → Int) (s : Int) (hs : 0 < s)
    (symmetry : ∀ i ∈ is, ∀ j ∈ is, off i j = off j i)
    (diagonalBound : ∀ i ∈ is, 64 * s ≤ diagonal i)
    (tailBound : ∀ i ∈ is, total is (fun j => magnitude (off i j)) ≤ 25 * s) :
    ((39*s)*(39*s)) * total is (fun i => z i * z i) ≤
      total is (fun i => let y := observe is diagonal off z i; y * y) := by
  apply squared_energy_lower_bound is diagonal off z (39*s) (by omega) symmetry
  intro i hi
  have hd := diagonalBound i hi
  have ht := tailBound i hi
  omega

end ResponsibilityOS.RowMargin
