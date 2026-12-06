import ResponsibilityOS.RowMargin
import ResponsibilityOS.BeaconEvidence

/-!
# Local observation certificates on finite rational grids

All sums run over explicitly finite lists. Matrix numerators share a positive
denominator; state and noise may be put on a further common grid. Powers of
the diagonal numerator are retained instead of rounding intermediate results.
The continuous kernel enclosures are inputs, as in `BeaconEvidence`.
-/

namespace ResponsibilityOS.ObservationClosure
open RowMargin

/-- Absolute value in the same signed grid as the quantities it bounds. -/
def mag (x : Int) : Int := x.natAbs

private theorem mag_nonneg (x : Int) : 0 ≤ mag x := Int.ofNat_zero_le _
private theorem mag_mul (a b : Int) : mag (a*b) = mag a * mag b := by
  simp [mag, Int.natAbs_mul]
private theorem mag_add (a b : Int) : mag (a+b) ≤ mag a + mag b := by
  simpa [mag, Int.ofNat_add] using Int.ofNat_le.mpr (Int.natAbs_add_le a b)
private theorem mag_sub (a b : Int) : mag (a-b) ≤ mag a + mag b := by
  simpa [mag, Int.ofNat_add] using Int.ofNat_le.mpr (Int.natAbs_sub_le a b)
private theorem mag_of_nonneg {a : Int} (h : 0 ≤ a) : mag a = a :=
  Int.natAbs_of_nonneg h

def dot (is : List ι) (u v : ι → Int) := total is (fun i => u i * v i)
def mass (is : List ι) (u : ι → Int) := total is (fun i => mag (u i))
def rowMul (is : List ι) (w : ι → Int) (A : ι → ι → Int) (j : ι) :=
  dot is w (fun i => A i j)

private theorem mag_total (is : List ι) (f : ι → Int) :
    mag (total is f) ≤ total is (fun i => mag (f i)) := by
  induction is with
  | nil => exact Int.le_refl 0
  | cons i rest ih =>
    exact Int.le_trans (mag_add _ _) (Int.add_le_add (Int.le_refl _) ih)

theorem signed_dot_bound (is : List ι) (w x : ι → Int) :
    mag (dot is w x) ≤ total is (fun i => mag (w i) * mag (x i)) := by
  simpa only [dot, mag_mul] using mag_total is (fun i => w i * x i)

theorem bounded_dot (is : List ι) (w x : ι → Int) (X : Int)
    (hx : ∀ i ∈ is, mag (x i) ≤ X) : mag (dot is w x) ≤ mass is w * X := by
  apply Int.le_trans (signed_dot_bound is w x)
  rw [mass, ← total_mul_right]
  exact total_mono is fun i hi => Int.mul_le_mul_of_nonneg_left (hx i hi) (mag_nonneg _)

/-- The 1-norm of a row times a matrix is bounded by the maximum absolute
row sum, without symmetry or a restriction on dimension. -/
theorem row_mass_bound (is : List ι) (w : ι → Int) (A : ι → ι → Int)
    (C : Int) (rows : ∀ i ∈ is, mass is (A i) ≤ C) :
    mass is (rowMul is w A) ≤ mass is w * C := by
  unfold mass rowMul
  apply Int.le_trans (total_mono is (fun j _ => signed_dot_bound is w (fun i => A i j)))
  rw [swap_totals, ← total_mul_right]
  apply total_mono
  intro i hi
  rw [total_mul_left]
  exact Int.mul_le_mul_of_nonneg_left (rows i hi) (mag_nonneg _)

private theorem dot_assoc (is : List ι) (w : ι → Int) (A : ι → ι → Int) (x : ι → Int) :
    dot is (rowMul is w A) x = dot is w (fun i => dot is (A i) x) := by
  unfold dot rowMul dot
  simp only [← total_mul_right, ← total_mul_left, Int.mul_assoc]
  exact swap_totals is is _

private theorem dot_sub (is : List ι) (u v x : ι → Int) :
    dot is (fun i => u i - v i) x = dot is u x - dot is v x := by
  simp only [dot, Int.sub_mul, total_sub]

private theorem dot_sub_right (is : List ι) (w u v : ι → Int) :
    dot is w (fun i => u i - v i) = dot is w u - dot is w v := by
  simp only [dot, Int.mul_sub, total_sub]

/-- Residual and nominal matrix computed by the receiver. The only error
constraints needed on observations are those with a nonzero weight. -/
theorem actual_certificate_sound (is : List ι) (target w x y err : ι → Int)
    (H M : ι → ι → Int) (X Δ : Int) (hx0 : 0 ≤ X)
    (hx : ∀ i ∈ is, mag (x i) ≤ X)
    (hmodel : ∀ i ∈ is, w i ≠ 0 → mass is (fun j => H i j - M i j) ≤ Δ)
    (hobs : ∀ i ∈ is, w i ≠ 0 → mag (dot is (M i) x - y i) ≤ err i) :
    mag (dot is target x - dot is w y) ≤
      mass is (fun j => target j - rowMul is w H j) * X +
      mass is w * (Δ*X) + total is (fun i => mag (w i) * err i) := by
  let r := fun j => target j - rowMul is w H j
  let m := fun i => dot is (fun j => H i j - M i j) x
  let e := fun i => dot is (M i) x - y i
  have id : dot is target x - dot is w y = dot is r x + dot is w m + dot is w e := by
    simp only [r, m, e, dot_sub, dot_sub_right, dot_assoc]
    omega
  have mb : mag (dot is w m) ≤ mass is w * (Δ*X) := by
    apply Int.le_trans (signed_dot_bound is w m)
    rw [mass, ← total_mul_right]
    apply total_mono
    intro i hi
    by_cases h : w i = 0
    · simp [h, mag]
    · exact Int.mul_le_mul_of_nonneg_left
        (Int.le_trans (bounded_dot is _ x X hx)
          (Int.mul_le_mul_of_nonneg_right (hmodel i hi h) hx0)) (mag_nonneg _)
  have eb : mag (dot is w e) ≤ total is (fun i => mag (w i) * err i) := by
    apply Int.le_trans (signed_dot_bound is w e)
    apply total_mono
    intro i hi
    by_cases h : w i = 0
    · simp [h, mag]
    · exact Int.mul_le_mul_of_nonneg_left (hobs i hi h) (mag_nonneg _)
  rw [id]
  exact Int.le_trans (mag_add _ _) (Int.add_le_add
    (Int.le_trans (mag_add _ _) (Int.add_le_add (bounded_dot is r x X hx) mb)) eb)

/-- Scaled identity minus the observation matrix. The physical operator is
`op D H / D`, where D is the positive numerator of the midpoint diagonal. -/
def op [DecidableEq ι] (D : Int) (H : ι → ι → Int) (i j : ι) :=
  (if i = j then D else 0) - H i j

private theorem dot_diag [DecidableEq ι] (is : List ι) (w : ι → Int) (D : Int) (j : ι)
    (nd : is.Nodup) : dot is w (fun i => if i = j then D else 0) =
      if j ∈ is then D * w j else 0 := by
  induction is with
  | nil => simp [dot, total]
  | cons i rest ih =>
    obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp nd
    change w i * _ + dot rest w _ = _
    rw [ih hnd]
    by_cases h : i = j
    · subst j; simp [hnot, Int.mul_comm]
    · simp [h, Ne.symm h]

theorem row_op [DecidableEq ι] (is : List ι) (w : ι → Int) (H : ι → ι → Int)
    (D : Int) (nd : is.Nodup) (j : ι) (hj : j ∈ is) :
    rowMul is w (op D H) j = D*w j - rowMul is w H j := by
  unfold rowMul op
  rw [dot_sub_right, dot_diag is w D j nd, if_pos hj]

/-- Numerator of the k-th row power, on denominator D^k. -/
def powerRow (is : List ι) (A : ι → ι → Int) (target : ι → Int) : Nat → ι → Int
  | 0 => target
  | n+1 => fun j => rowMul is (powerRow is A target n) A j

/-- Numerator of the Neumann observation weights, scaled so that the joint
residual is on denominator D^n. The factor converting a physical observation
to the matrix numerator grid is applied to observations outside this function. -/
def weights (is : List ι) (A : ι → ι → Int) (target : ι → Int) (D : Int) : Nat → ι → Int
  | 0 => fun _ => 0
  | n+1 => fun j => D * weights is A target D n j + powerRow is A target n j

theorem residual_telescopes [DecidableEq ι] (is : List ι) (H : ι → ι → Int)
    (target : ι → Int) (D : Int) (nd : is.Nodup) (n : Nat) (j : ι) (hj : j ∈ is) :
    D^n * target j - rowMul is (weights is (op D H) target D n) H j =
      powerRow is (op D H) target n j := by
  induction n with
  | zero => simp [weights, powerRow, rowMul, dot, total_zero]
  | succ n ih =>
    let w := powerRow is (op D H) target n
    let l := weights is (op D H) target D n
    have add : rowMul is (fun i => D*l i + w i) H j =
        D*rowMul is l H j + rowMul is w H j := by
      simp only [rowMul, dot, Int.add_mul, Int.mul_assoc, total_add, total_mul_left]
    change D^(n+1)*target j - rowMul is (fun i => D*l i + w i) H j =
      rowMul is w (op D H) j
    change D^n * target j - rowMul is l H j = w j at ih
    rw [add, row_op is w H D nd j hj, ← ih, Int.mul_sub, Int.pow_succ]
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega

theorem power_mass_bound (is : List ι) (A : ι → ι → Int) (target : ι → Int)
    (C : Int) (hc : 0 ≤ C) (rows : ∀ i ∈ is, mass is (A i) ≤ C) (n : Nat) :
    mass is (powerRow is A target n) ≤ mass is target * C^n := by
  induction n with
  | zero => simp [powerRow]
  | succ n ih =>
    exact Int.le_trans (row_mass_bound is _ A C rows)
      (by simpa [Int.pow_succ, Int.mul_assoc] using Int.mul_le_mul_of_nonneg_right ih hc)

/-- Integer distance on the one-dimensional pulse index set. -/
def distance (i j : Nat) := (i-j) + (j-i)

private theorem dot_zero (is : List ι) (w v : ι → Int)
    (hz : ∀ i ∈ is, w i * v i = 0) : dot is w v = 0 :=
  (total_congr is hz).trans (total_zero is)

theorem power_support (is : List Nat) (A : Nat → Nat → Int) (j R : Nat)
    (band : ∀ i k, R < distance i k → A i k = 0) (n k : Nat)
    (far : n*R < distance j k) :
    powerRow is A (fun i => if i = j then 1 else 0) n k = 0 := by
  induction n generalizing k with
  | zero =>
    have h : k ≠ j := by intro h; subst k; simp [distance] at far
    simp [powerRow, h]
  | succ n ih =>
    apply dot_zero
    intro i _
    by_cases h : n*R < distance j i
    · rw [ih i h, Int.zero_mul]
    · have g : R < distance i k := by
        simp only [Nat.succ_mul, distance] at *
        omega
      rw [band i k g, Int.mul_zero]

theorem weights_support (is : List Nat) (A : Nat → Nat → Int) (j R : Nat) (D : Int)
    (band : ∀ i k, R < distance i k → A i k = 0) (n k : Nat)
    (far : n*R < distance j k) :
    weights is A (fun i => if i = j then 1 else 0) D (n+1) k = 0 := by
  induction n generalizing k with
  | zero => simp [weights, power_support is A j R band 0 k far]
  | succ n ih =>
    have f : n*R < distance j k := by rw [Nat.succ_mul] at far; omega
    change D * weights is A _ D (n+1) k + powerRow is A _ (n+1) k = 0
    rw [ih k f, power_support is A j R band (n+1) k far]
    simp


open BeaconEvidence (scaleK kernelTable)

/-- Choose s clearing the denominators 1024·k² for the finitely many offsets
k ≥ 4 in the matrix. The division then represents the exact analytic endpoint. -/
def kernelBox (s k : Nat) : Nat × Nat :=
  if k < 4 then
    let p := kernelTable.getD k (0, 0)
    (p.1*s, p.2*s)
  else (0, scaleK*s/(1024*k*k))

theorem kernel_off_majorant (s k : Nat) (hk : 0 < k) :
    1024*k*k*(kernelBox s k).2 ≤ scaleK*s := by
  by_cases h : k < 4
  · have numeric : ∀ i : Fin 4, 0 < i.val →
        1024*i.val*i.val*(kernelTable.getD i.val (0, 0)).2 ≤ scaleK := by decide
    simpa [kernelBox, h, Nat.mul_assoc] using Nat.mul_le_mul_right s (numeric ⟨k,h⟩ hk)
  · simpa [kernelBox, h, Nat.mul_comm] using Nat.div_mul_le_self (scaleK*s) (1024*k*k)

def diag (s : Nat) : Int :=
  ((kernelBox s 0).1 : Int) + (kernelBox s 0).2

/-- Twice the midpoint in the kernelBox grid, zero outside the selected band. -/
def nominal (s R i j : Nat) : Int :=
  let p := kernelBox s (distance i j)
  if distance i j ≤ R then (p.1 : Int) + p.2 else 0

def inBox (s : Nat) (M : Nat → Nat → Int) (i j : Nat) : Prop :=
  let b := kernelBox s (distance i j)
  2*(b.1 : Int) ≤ M i j ∧ M i j ≤ 2*(b.2 : Int)

def offCost (is : List Nat) (s i : Nat) : Int :=
  total is (fun j => if i = j then 0 else (2 : Int)*(kernelBox s (distance i j)).2)

/-- Row-specific error in the doubled grid: widths on the band and the entire
off-band box upper endpoint outside. In particular it includes the diagonal width. -/
def deltaRow (is : List Nat) (s R i : Nat) : Int :=
  total is (fun j =>
    let b := kernelBox s (distance i j)
    if distance i j ≤ R then (b.2 : Int) - b.1 else 2*(b.2 : Int))

private theorem mag_le {z a : Int} (lo : -a ≤ z) (hi : z ≤ a) : mag z ≤ a := by
  by_cases h : 0 ≤ z
  · simpa [mag_of_nonneg h] using hi
  · rw [mag, Int.ofNat_natAbs_of_nonpos (by omega : z ≤ 0)]
    omega

theorem box_delta_bound (is : List Nat) (s R i : Nat) (M : Nat → Nat → Int)
    (boxes : ∀ j ∈ is, inBox s M i j) :
    mass is (fun j => nominal s R i j - M i j) ≤ deltaRow is s R i := by
  apply total_mono
  intro j hj
  have box := boxes j hj
  unfold inBox at box
  dsimp only at box
  by_cases h : distance i j ≤ R <;> simp only [nominal, h, if_true, if_false]
  · exact mag_le (by omega) (by omega)
  · exact mag_le (by omega) (by omega)

theorem nominal_banded (s R : Nat) (D : Int) (i j : Nat) (h : R < distance i j) :
    op D (nominal s R) i j = 0 := by
  have ne : i ≠ j := by intro eq; subst j; simp [distance] at h
  simp [op, nominal, ne, Nat.not_le_of_lt h]

private theorem diag_value (s : Nat) : diag s = 38307648433896*(s : Int) := by
  change ((16392061235604*s : Nat) : Int) + ((21915587198292*s : Nat) : Int) = _
  simp only [Int.natCast_mul, Int.reduceNatCast]
  omega

private theorem basic_row (is : List Nat) (D B : Int) (f : Nat → Int) (i : Nat)
    (nd : is.Nodup) (hi : i ∈ is) (hdiag : mag (D - f i) ≤ B)
    (g : Nat → Int) (hoff : ∀ j ∈ is, i ≠ j → mag (0 - f j) ≤ g j) :
    mass is (fun j => (if i = j then D else 0) - f j) ≤
      B + total is (fun j => if i = j then 0 else g j) := by
  let indicator := fun j => if i = j then B else 0
  have single : total is indicator = B := by
    have hx := dot_diag is (fun _ => 1) B i nd
    simpa only [dot, Int.one_mul, Int.mul_one, if_pos hi, indicator, eq_comm] using hx
  rw [← single, ← total_add]
  apply total_mono
  intro j hj
  by_cases eq : i = j
  · subst j; simpa [indicator] using hdiag
  · simpa [indicator, eq] using hoff j hj eq

/-- The same certified shell budget gives separate contraction estimates for the
true operator and the actual band-midpoint operator. All bounds are on scale
2·10^14·s; the denominator of the operators is the positive diagonal `diag s`. -/
theorem beacon_row_budgets (is : List Nat) (nd : is.Nodup) (s R i : Nat)
    (hs : 0 < s) (hi : i ∈ is) (M : Nat → Nat → Int)
    (boxes : ∀ j ∈ is, inBox s M i j)
    (cross : offCost is s i ≤ 781250000000*(s : Int)) :
    let C := (6304775962688 : Int)*s
    mass is (op (diag s) M i) ≤ C ∧ mass is (op (diag s) (nominal s R) i) ≤ C ∧
      6*C < diag s := by
  let g := fun j => (2 : Int) * (kernelBox s (distance i j)).2
  have budget : total is (fun j => if i = j then 0 else g j) ≤ 781250000000*(s : Int) := cross
  have atDiag := boxes i hi
  simp only [inBox, distance, Nat.sub_self, Nat.zero_add] at atDiag
  change 2 * ((16392061235604*s : Nat) : Int) ≤ M i i ∧
    M i i ≤ 2 * ((21915587198292*s : Nat) : Int) at atDiag
  simp only [Int.natCast_mul, Int.reduceNatCast] at atDiag
  have diagB : mag (diag s - M i i) ≤ 5523525962688*(s : Int) := by
    rw [diag_value]
    exact mag_le (by omega) (by omega)
  have t := basic_row is (diag s) _ (M i) i nd hi diagB g (fun j hj _ => by
    have bx := boxes j hj
    dsimp [inBox] at bx
    exact mag_le (by dsimp [g]; omega) (by dsimp [g]; omega))
  have dz : nominal s R i i = diag s := by simp [nominal, distance, diag]
  have az : mag (diag s - nominal s R i i) ≤ 0 := by simp [dz, mag]
  have a := basic_row is (diag s) 0 (nominal s R i) i nd hi az g (fun j hj _ => by
    have bx := boxes j hj
    dsimp [inBox] at bx
    dsimp [g, nominal]
    split <;> exact mag_le (by omega) (by omega))
  change mass is (fun j => (if i = j then diag s else 0) - M i j) ≤ _ ∧
    mass is (fun j => (if i = j then diag s else 0) - nominal s R i j) ≤ _ ∧ _
  rw [diag_value] 
  rw [diag_value] at t a
  omega


private theorem count_interval (p : Nat → Bool) (lo hi : Nat)
    (inside : ∀ k, p k = true → lo ≤ k ∧ k < hi) (lh : lo ≤ hi) (N : Nat) :
    ((List.range N).filter p).length ≤ min N hi - min N lo := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases h : p N = true
    · have e := inside N h
      simp [h]
      omega
    · simp [h]
      omega

/-- Number of acquired *distinct* rows for n+1 static iterations; both the
boundary clipping and the full size of the system are accounted for. -/
theorem observation_count (N j R n : Nat) (D : Int) (A : Nat → Nat → Int)
    (band : ∀ i k, R < distance i k → A i k = 0) :
    let w := weights (List.range N) A (fun i => if i = j then 1 else 0) D (n+1)
    ((List.range N).filter (fun k => w k != 0)).length ≤ min N (2*(n*R)+1) := by
  let w := weights (List.range N) A (fun i => if i = j then 1 else 0) D (n+1)
  let r := n*R
  have inside (k : Nat) (hp : (w k != 0) = true) : j-r ≤ k ∧ k < j+r+1 := by
    have h : distance j k ≤ r := by
      apply Nat.le_of_not_lt
      intro far
      have z : w k = 0 := weights_support _ A j R D band n k far
      simp [z] at hp
    simp only [distance] at h
    omega
  have h := count_interval (fun k => w k != 0) (j-r) (j+r+1) inside (by omega) N
  change ((List.range N).filter (fun k => w k != 0)).length ≤ min N (2*r+1)
  omega

/-- Two runs of the finite-band nominal dynamics agree at the target whenever
their *actually used* input cone agrees. Equal initial data suffice; in the
window construction both are initialized at zero. -/
theorem input_cone_suffices (is : List Nat) (A : Nat → Nat → Int) (R : Nat)
    (band : ∀ i k, R < distance i k → A i k = 0) (D : Int) (hd : 0 < D) (n : Nat)
    (z z' v v' : Nat → Nat → Int) (start : ∀ i ∈ is, z 0 i = z' 0 i)
    (step : ∀ t, t < n → ∀ i ∈ is, D*z (t+1) i = dot is (A i) (z t) + D*v t i)
    (step' : ∀ t, t < n → ∀ i ∈ is, D*z' (t+1) i = dot is (A i) (z' t) + D*v' t i)
    (j : Nat) (hj : j ∈ is)
    (agree : ∀ t, t < n → ∀ i ∈ is, distance j i ≤ (n-1-t)*R → v t i = v' t i) :
    z n j = z' n j := by
  induction n generalizing j with
  | zero => exact start j hj
  | succ n ih =>
    have equal : dot is (A j) (z n) = dot is (A j) (z' n) := by
      apply total_congr
      intro i hi
      by_cases h : distance j i ≤ R
      · apply congrArg (fun q => A j i * q)
        apply ih (fun t ht => step t (by omega)) (fun t ht => step' t (by omega)) i hi
        intro t ht k hk near
        apply agree t (by omega) k hk
        have e : n+1-1-t = (n-1-t)+1 := by omega
        rw [e, Nat.succ_mul]
        simp only [distance] at *
        omega
      · simp [band j i (by omega)]
    have u := agree n (by omega) j hj (by simp [distance])
    have eq : D*z (n+1) j = D*z' (n+1) j := by
      rw [step n (by omega) j hj, step' n (by omega) j hj, equal, u]
    exact Int.eq_of_mul_eq_mul_left (by omega : D ≠ 0) eq

/-- Upper bound before clipping and cancellations, counting input coordinates
separately at different times. -/
def coneCount (R : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => coneCount R n + (2*n*R+1)

theorem cone_count_formula (R n : Nat) : coneCount R n = n + R*n*(n-1) := by
  induction n with
  | zero => simp [coneCount]
  | succ n ih =>
    rw [coneCount, ih]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.two_mul, Nat.mul_two, Nat.add_sub_cancel, Nat.succ_sub_one, Nat.succ_eq_add_one, Nat.mul_add, Nat.add_mul,
        Nat.mul_one, Nat.one_mul, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
      omega

/-- On denominator D^(n-1), this is the finite sum of powers of C/D. -/
def geometric (D C : Int) : Nat → Int
  | 0 => 0
  | n+1 => D * geometric D C n + C^n

theorem geometric_reverse (D C : Int) (n : Nat) :
    geometric D C (n+1) = C * geometric D C n + D^n := by
  induction n with
  | zero => simp [geometric]
  | succ n ih =>
    calc
      geometric D C (n+2) = D * geometric D C (n+1) + C^(n+1) := rfl
      _ = D * (C*geometric D C n + D^n) + C^(n+1) := by rw [ih]
      _ = C * (D*geometric D C n + C^n) + D^(n+1) := by
        simp only [Int.pow_succ, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        omega


/-- Scaled design error for a unit coordinate, with combined model and noise
budget K. The actual radius is this numerator divided by D^n. -/
def designNumerator (D C X K : Int) (n : Nat) : Int :=
  C^n*X + geometric D C n*K

theorem geometric_identity (D C : Int) (n : Nat) :
    (D-C) * geometric D C n = D^n - C^n := by
  induction n with
  | zero => simp [geometric]
  | succ n ih =>
    change (D-C)*(D*geometric D C n + C^n) = _
    rw [Int.mul_add, Int.mul_left_comm (D-C) D, ih, Int.mul_sub, Int.sub_mul]
    simp only [Int.pow_succ, Int.mul_comm, Int.mul_assoc, Int.mul_left_comm]
    omega

/-- For 0 ≤ C < D, division by (D−C)D^n yields
F+(X−F)(C/D)^n where F=K/(D−C). -/
theorem design_floor_identity (D C X K : Int) (n : Nat) :
    (D-C)*designNumerator D C X K n =
      D^n*K + C^n*((D-C)*X-K) := by
  rw [designNumerator, Int.mul_add, ← Int.mul_assoc (D-C) (geometric D C n),
    geometric_identity, Int.sub_mul, Int.mul_sub]
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-- Cross-multiplication compares consecutive normalized radii even when K is
large. With C=0 and n>0 the difference vanishes. No diminishing-error
assumption or division by D−C is needed for this identity. -/
theorem design_step_difference (D C X K : Int) (n : Nat) :
    designNumerator D C X K (n+1) - D*designNumerator D C X K n =
      C^n*(K-(D-C)*X) := by
  simp only [designNumerator, geometric, Int.pow_succ, Int.mul_sub, Int.sub_mul,
    Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem design_nonincreasing (D C X K : Int) (hc : 0 ≤ C)
    (h : K ≤ (D-C)*X) (n : Nat) :
    designNumerator D C X K (n+1) ≤ D*designNumerator D C X K n := by
  have sign := Int.mul_nonpos_of_nonneg_of_nonpos (Int.pow_nonneg (m := n) hc)
    (show K-(D-C)*X ≤ 0 by omega)
  rw [← design_step_difference] at sign
  omega

theorem design_nondecreasing (D C X K : Int) (hc : 0 ≤ C)
    (h : (D-C)*X ≤ K) (n : Nat) :
    D*designNumerator D C X K n ≤ designNumerator D C X K (n+1) := by
  have sign := Int.mul_nonneg (Int.pow_nonneg (m := n) hc) (show 0 ≤ K-(D-C)*X by omega)
  rw [← design_step_difference] at sign
  omega

private theorem mass_step (is : List ι) (D : Int) (hd : 0 ≤ D) (u v : ι → Int) :
    mass is (fun i => D*u i + v i) ≤ D * mass is u + mass is v := by
  unfold mass
  rw [← total_mul_left, ← total_add]
  apply total_mono
  intro i _
  simpa [mag_mul, mag_of_nonneg hd] using mag_add (D*u i) (v i)

theorem weight_mass_bound (is : List ι) (A : ι → ι → Int) (target : ι → Int)
    (C D : Int) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (rows : ∀ i ∈ is, mass is (A i) ≤ C) (n : Nat) :
    mass is (weights is A target D n) ≤ mass is target * geometric D C n := by
  induction n with
  | zero => simp [weights, geometric, mass, mag, total_zero]
  | succ n ih =>
    have h := Int.add_le_add (Int.mul_le_mul_of_nonneg_left ih hd)
      (power_mass_bound is A target C hc rows n)
    exact Int.le_trans (mass_step is D hd _ _) (by
      simpa only [geometric, Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using h)

/-- Design-time bound for the static estimator. Here observations are in the
same product grid as Mx, so physical noise is multiplied by the matrix scale.
The target can be any signed functional; for a single coordinate its mass is 1. -/
theorem static_design_bound [DecidableEq ι] (is : List ι) (nd : is.Nodup)
    (H M : ι → ι → Int) (target x y : ι → Int) (D C X Δ η : Int) (n : Nat)
    (hd : 0 < D) (hc : 0 ≤ C) (hx0 : 0 ≤ X) (hΔ : 0 ≤ Δ) (hη : 0 ≤ η)
    (rows : ∀ i ∈ is, mass is (op D H i) ≤ C) (hx : ∀ i ∈ is, mag (x i) ≤ X)
    (hmodel : ∀ i ∈ is, mass is (fun j => H i j - M i j) ≤ Δ)
    (hobs : ∀ i ∈ is, weights is (op D H) target D n i ≠ 0 →
      mag (dot is (M i) x - y i) ≤ η) :
    let w := weights is (op D H) target D n
    mag (D^n * dot is target x - dot is w y) ≤
      mass is target * C^n * X + mass is target * geometric D C n * (Δ*X + η) := by
  let w := weights is (op D H) target D n
  have h := actual_certificate_sound is (fun j => D^n * target j) w x y (fun _ => η)
    H M X Δ hx0 hx (fun i hi _ => hmodel i hi) hobs
  have eq : mass is (fun j => D^n * target j - rowMul is w H j) =
      mass is (powerRow is (op D H) target n) :=
    total_congr is fun j hj => congrArg mag (residual_telescopes is H target D nd n j hj)
  have eqTarget : dot is (fun j => D^n * target j) x = D^n * dot is target x := by
    simp only [dot, Int.mul_assoc, total_mul_left]
  rw [eqTarget, eq, total_mul_right] at h
  change _ ≤ _ + mass is w * (Δ*X) + mass is w * η at h
  rw [Int.add_assoc, ← Int.mul_add] at h
  exact Int.le_trans h (Int.add_le_add
    (Int.mul_le_mul_of_nonneg_right (power_mass_bound is _ target C hc rows n) hx0)
    (Int.mul_le_mul_of_nonneg_right (weight_mass_bound is _ target C D hc (by omega) rows n)
      (Int.add_nonneg (Int.mul_nonneg hΔ hx0) hη)))

private theorem scaled_dot (is : List ι) (row x : ι → Int) (s B : Int) (hs : 0 ≤ s)
    (hx : ∀ j ∈ is, s*mag (x j) ≤ B) : s*mag (dot is row x) ≤ mass is row * B := by
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_left (signed_dot_bound is row x) hs)
  rw [← total_mul_left, mass, ← total_mul_right]
  apply total_mono
  intro j hj
  rw [Int.mul_left_comm]
  exact Int.mul_le_mul_of_nonneg_left (hx j hj) (mag_nonneg _)

/-- State invariance for the specified feedback system, given a certified input
budget. This concerns the true operator, independently of the estimator. -/
theorem state_invariant (is : List ι) (T : ι → ι → Int) (x u : Nat → ι → Int)
    (D C X U : Int) (n : Nat) (hd : 0 < D) (hx0 : 0 ≤ X)
    (rows : ∀ i ∈ is, mass is (T i) ≤ C)
    (initial : ∀ i ∈ is, mag (x 0 i) ≤ X)
    (input : ∀ t, t < n → ∀ i ∈ is, mag (u t i) ≤ U)
    (budget : C*X + D*U ≤ D*X)
    (step : ∀ t, t < n → ∀ i ∈ is, D*x (t+1) i = dot is (T i) (x t) + D*u t i)
    : ∀ i ∈ is, mag (x n i) ≤ X := by
  induction n with
  | zero => exact initial
  | succ n ih =>
    intro i hi
    have prev := ih (fun t ht => input t (by omega)) (fun t ht => step t (by omega))
    have h := mag_add (dot is (T i) (x n)) (D*u n i)
    rw [← step n (by omega) i hi, mag_mul, mag_mul, mag_of_nonneg (Int.le_of_lt hd)] at h
    exact Int.le_of_mul_le_mul_left (Int.le_trans h (Int.le_trans
      (Int.add_le_add (Int.le_trans (bounded_dot is (T i) (x n) X prev)
        (Int.mul_le_mul_of_nonneg_right (rows i hi) hx0))
        (Int.mul_le_mul_of_nonneg_left (input n (by omega) i hi) (Int.le_of_lt hd))) budget)) hd

private theorem error_identity [DecidableEq ι] (is : List ι)
    (H M : ι → ι → Int) (x z : ι → Int) (D : Int) (i : ι) :
    dot is (op D M i) x - dot is (op D H i) z =
      dot is (op D H i) (fun j => x j - z j) + dot is (fun j => H i j - M i j) x := by
  have conv (K : ι → ι → Int) (f : ι → Int) : dot is (op D K i) f =
      dot is (fun j => if i = j then D else 0) f - dot is (K i) f :=
    dot_sub is _ _ _
  rw [dot_sub_right, dot_sub, conv M x, conv H x, conv H z]
  omega

/-- Finite-window dynamics from the same M and H as the static certificate.
u,v have state units; z starts at zero. Bounds hold on the common state grid,
for arbitrary finite dimension and horizon, including n=0. -/
theorem trajectory_error_bound [DecidableEq ι] (is : List ι) (H M : ι → ι → Int)
    (x z u v : Nat → ι → Int) (D C X Δ ζ : Int) (n : Nat) (hd : 0 < D)
    (hx0 : 0 ≤ X)
    (rows : ∀ i ∈ is, mass is (op D H i) ≤ C)
    (hmodel : ∀ i ∈ is, mass is (fun j => H i j - M i j) ≤ Δ)
    (hx : ∀ t, t ≤ n → ∀ i ∈ is, mag (x t i) ≤ X) (hz : ∀ i ∈ is, z 0 i = 0)
    (input : ∀ t, t < n → ∀ i ∈ is, mag (u t i - v t i) ≤ ζ)
    (trueStep : ∀ t, t < n → ∀ i ∈ is, D*x (t+1) i = dot is (op D M i) (x t) + D*u t i)
    (nomStep : ∀ t, t < n → ∀ i ∈ is, D*z (t+1) i = dot is (op D H i) (z t) + D*v t i)
    : ∀ i ∈ is, D^n * mag (x n i - z n i) ≤
      C^n * X + geometric D C n * (Δ*X + D*ζ) := by
  induction n with
  | zero => intro i hi; simpa [geometric, hz i hi] using hx 0 (by omega) i hi
  | succ n ih =>
    intro i hi
    have prev := ih (fun t ht => hx t (by omega)) (fun t ht => input t (by omega))
      (fun t ht => trueStep t (by omega)) (fun t ht => nomStep t (by omega))
    let B := C^n * X + geometric D C n * (Δ*X + D*ζ)
    let a := dot is (op D H i) (fun j => x n j - z n j)
    let m := dot is (fun j => H i j - M i j) (x n)
    have hstep : D*(x (n+1) i - z (n+1) i) = a + m + D*(u n i-v n i) := by
      rw [Int.mul_sub, trueStep n (by omega) i hi, nomStep n (by omega) i hi, Int.mul_sub]
      have id := error_identity is H M (x n) (z n) D i
      change _ = a+m at id
      omega
    have h := mag_add (a+m) (D*(u n i-v n i))
    rw [← hstep, mag_mul, mag_mul, mag_of_nonneg (Int.le_of_lt hd)] at h
    have dm := Int.le_trans (bounded_dot is _ _ X (hx n (by omega)))
      (Int.mul_le_mul_of_nonneg_right (hmodel i hi) hx0)
    have sum := Int.add_le_add (Int.le_trans (mag_add a m) (Int.add_le_add (Int.le_refl _) dm))
      (Int.mul_le_mul_of_nonneg_left (input n (by omega) i hi) (Int.le_of_lt hd))
    have scaled := Int.mul_le_mul_of_nonneg_left (Int.le_trans h sum)
      (Int.pow_nonneg (m := n) (Int.le_of_lt hd))
    have sa := scaled_dot is (op D H i) (fun j => x n j - z n j) (D^n) B
      (Int.pow_nonneg (Int.le_of_lt hd)) prev
    have bpos : 0 ≤ B := Int.le_trans (Int.mul_nonneg (Int.pow_nonneg (Int.le_of_lt hd))
      (mag_nonneg _)) (prev i hi)
    have ca := Int.le_trans sa (Int.mul_le_mul_of_nonneg_right (rows i hi) bpos)
    change D^n * mag a ≤ C*B at ca
    rw [← Int.mul_assoc, ← Int.pow_succ, Int.add_assoc, Int.mul_add] at scaled
    apply Int.le_trans scaled
    apply Int.le_trans (Int.add_le_add ca (Int.le_refl _))
    rw [geometric_reverse, Int.pow_succ]
    simp only [B, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega

/-- Numerators for one side of a row, at distances R+1 through R+count.
Different counts truncate the left and right sides at their actual endpoints. -/
def shellSum (a : Nat → Nat) (R : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => a (R+1) + shellSum a (R+1) n

/-- Discrete reciprocal-square tail, on any common positive denominator S.
Multiplication by R+1 telescopes the term with the remaining tail. -/
theorem one_sided_tail (S : Nat) (a : Nat → Nat)
    (entry : ∀ k, 0 < k → 1024*k*k*a k ≤ S) (R count : Nat) :
    1024*R*shellSum a R count ≤ S := by
  induction count generalizing R with
  | zero => simp [shellSum]
  | succ count ih =>
    have atom : 1024*R*(R+1)*a (R+1) ≤ S :=
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left 1024 (Nat.le_succ R)))) (entry (R+1) (by omega))
    have tail := Nat.mul_le_mul_left R (ih (R+1))
    have h := Nat.add_le_add atom tail
    have scaled : (R+1)*(1024*R*shellSum a R (count+1)) ≤ (R+1)*S := by
      simpa [shellSum, Nat.mul_add, Nat.add_mul, Nat.mul_comm,
        Nat.mul_left_comm, Nat.mul_assoc, Nat.add_comm] using h
    exact Nat.le_of_mul_le_mul_left scaled (by omega)

/-- For source row i the side lengths outside radius R are i−R and
(N−1−i)−R in truncated natural subtraction. No periodic wrap is used. -/
theorem spatial_tail_bound (S : Nat) (left right : Nat → Nat)
    (hl : ∀ k, 0 < k → 1024*k*k*left k ≤ S)
    (hr : ∀ k, 0 < k → 1024*k*k*right k ≤ S) (R nl nr : Nat) :
    512*R*(shellSum left R nl + shellSum right R nr) ≤ S := by
  have a := one_sided_tail S left hl R nl
  have b := one_sided_tail S right hr R nr
  rw [Nat.mul_add]
  simp only [Nat.mul_assoc] at a b ⊢
  omega

/-- R=0 uses a separate off-diagonal budget: the distance-one term and
the tail beyond distance one each cost at most S/1024 on each side. -/
theorem spatial_off_budget (S : Nat) (left right : Nat → Nat)
    (hl : ∀ k, 0 < k → 1024*k*k*left k ≤ S)
    (hr : ∀ k, 0 < k → 1024*k*k*right k ≤ S) (nl nr : Nat) :
    256*(shellSum left 0 nl + shellSum right 0 nr) ≤ S := by
  have side (a : Nat → Nat) (ha : ∀ k, 0 < k → 1024*k*k*a k ≤ S) (m : Nat) :
      512*shellSum a 0 m ≤ S := by
    cases m with
    | zero => simp [shellSum]
    | succ m =>
      have tail := one_sided_tail S a ha 1 m
      have first := ha 1 (by decide)
      simp only [Nat.mul_one] at tail first
      simp only [shellSum, Nat.zero_add, Nat.mul_add]
      omega
  have a := side left hl nl
  have b := side right hr nr
  rw [Nat.mul_add]
  omega


private theorem shell_snoc (a : Nat → Nat) (R m : Nat) :
    shellSum a R (m+1) = shellSum a R m + a (R+m+1) := by
  induction m generalizing R with
  | zero => simp [shellSum]
  | succ m ih =>
    change a (R+1) + shellSum a (R+1) (m+1) = (a (R+1) + shellSum a (R+1) m) + _
    rw [ih]
    simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem sum_append_one (xs : List Nat) (a : Nat) :
    (xs ++ [a]).sum = xs.sum + a := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

private theorem range_shell (a : Nat → Nat) (n : Nat) :
    ((List.range n).map (fun j => a (j+1))).sum = shellSum a 0 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, sum_append_one, ih, shell_snoc]

/-- Partition the actual row of the unwrapped index interval [0,N) into its
left and right distance shells. Works with a clipped weight (e.g. d > R). -/
theorem row_partition (a : Nat → Nat) (zero : a 0 = 0) {i N : Nat} (hi : i < N) :
    ((List.range N).map (fun j => a ((i-j)+(j-i)))).sum =
      shellSum a 0 i + shellSum a 0 (N-1-i) := by
  induction N generalizing i with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ_eq_map]
    cases i with
    | zero => simp [List.map_map, Function.comp_def, shellSum, zero, range_shell]
    | succ i =>
      simp only [List.map_cons, List.map_map, List.sum_cons, Function.comp_def,
        Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.zero_sub, Nat.add_zero]
      rw [ih (by omega : i < n), shell_snoc]
      have d : n-(i+1) = n-1-i := by omega
      simp [d, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

private theorem clip_shell (a : Nat → Nat) (R start m : Nat) (hs : start ≤ R) :
    shellSum (fun k => if R < k then a k else 0) start m =
      shellSum a R (start+m-R) := by
  induction m generalizing start with
  | zero => simp [shellSum, Nat.sub_eq_zero_of_le hs]
  | succ m ih =>
    by_cases eq : start = R
    · subst start
      have identical : ∀ t n, R ≤ t →
          shellSum (fun k => if R < k then a k else 0) t n = shellSum a t n := by
        intro t n
        induction n generalizing t with
        | zero => intro _; rfl
        | succ n hj => intro ht; simp [shellSum, show R < t+1 by omega, hj (t+1) (by omega)]
      rw [identical R _ (by omega)]
      congr 1
      omega
    · have h : start+1 ≤ R := by omega
      simp only [shellSum, if_neg (Nat.not_lt.mpr h), Nat.zero_add, ih _ h]
      congr 1
      omega

theorem canonical_row_tail (S : Nat) (a : Nat → Nat)
    (entry : ∀ k, 0 < k → 1024*k*k*a k ≤ S) {i N : Nat} (hi : i < N) (R : Nat) :
    512*R*((List.range N).map (fun j =>
      let k := (i-j)+(j-i); if R < k then a k else 0)).sum ≤ S := by
  rw [row_partition (fun k => if R < k then a k else 0) (by simp) hi,
      clip_shell a R 0 i (Nat.zero_le _), clip_shell a R 0 (N-1-i) (Nat.zero_le _)]
  exact spatial_tail_bound S a a entry entry R _ _

theorem canonical_off_budget (S : Nat) (a : Nat → Nat)
    (entry : ∀ k, 0 < k → 1024*k*k*a k ≤ S) {i N : Nat} (hi : i < N) :
    256*((List.range N).map (fun j => if i = j then 0 else a ((i-j)+(j-i)))).sum ≤ S := by
  let weight := fun k => if k = 0 then 0 else a k
  have h : (fun j => if i = j then 0 else a ((i-j)+(j-i))) =
      fun j => weight ((i-j)+(j-i)) := by
    funext j
    by_cases e : i = j
    · simp [e,weight]
    · simp [e,weight,show (i-j)+(j-i) ≠ 0 by omega]
  rw [h, row_partition weight (by simp [weight]) hi]
  exact spatial_off_budget S weight weight
    (fun k hk => by simpa [weight, Nat.ne_zero_of_lt hk] using entry k hk)
    (fun k hk => by simpa [weight, Nat.ne_zero_of_lt hk] using entry k hk) _ _

private theorem total_nat_cast (js : List Nat) (f : Nat → Nat) :
    RowMargin.total js (fun j => (f j : Int)) = ((js.map f).sum : Nat) := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [RowMargin.total, ih, Int.natCast_add]

theorem beacon_off_cost {N i : Nat} (hi : i < N) (s : Nat) :
    offCost (List.range N) s i ≤ 781250000000*(s : Int) := by
  let f := fun j => if i = j then 0 else (kernelBox s (distance i j)).2
  have hx := canonical_off_budget (BeaconEvidence.scaleK*s)
    (fun k => (kernelBox s k).2) (kernel_off_majorant s) hi
  change 256*((List.range N).map f).sum ≤ 100000000000000*s at hx
  have bound : ((List.range N).map f).sum ≤ 390625000000*s := by omega
  have hcast := Int.ofNat_le.mpr bound
  simp only [Int.natCast_mul, Int.reduceNatCast] at hcast
  have e : offCost (List.range N) s i =
      2 * RowMargin.total (List.range N) (fun j => (f j : Int)) := by
    rw [offCost, ← RowMargin.total_mul_left]
    apply RowMargin.total_congr
    intro j _
    by_cases h : i = j <;> simp [f,h]
  rw [e,total_nat_cast]
  omega

/-- No row-sum hypothesis is required for the indexed Beacon family: the
interval table and the 1/k² tail imply both contraction budgets. -/
theorem beacon_contraction {N i : Nat} (hi : i < N) (s R : Nat) (hs : 0 < s)
    (M : Nat → Nat → Int) (boxes : ∀ j ∈ List.range N, inBox s M i j) :
    let C := (6304775962688 : Int)*s
    mass (List.range N) (op (diag s) M i) ≤ C ∧
    mass (List.range N) (op (diag s) (nominal s R) i) ≤ C ∧ 6*C < diag s :=
  beacon_row_budgets _ List.nodup_range s R i hs (List.mem_range.mpr hi) M boxes
    (beacon_off_cost hi s)


private theorem ordered_kernel (s k : Nat) : (kernelBox s k).1 ≤ (kernelBox s k).2 := by
  by_cases h : k < 4
  · have ordered : ∀ i : Fin 4, (kernelTable.getD i.val (0,0)).1 ≤
        (kernelTable.getD i.val (0,0)).2 := by decide
    simpa [kernelBox, h] using Nat.mul_le_mul_right s (ordered ⟨k,h⟩)
  · simp [kernelBox, h]

private def widthAt (s k : Nat) := (kernelBox s k).2 - (kernelBox s k).1

private theorem clipped_width (f : Nat → Nat) (R start n : Nat) :
    shellSum (fun k => if k ≤ R then f k else 0) start n ≤ shellSum f start (R-start) := by
  induction n generalizing start with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    by_cases h : start < R
    · have eq : R-start = (R-(start+1))+1 := by omega
      rw [eq]
      simp only [shellSum, if_pos (show start+1 ≤ R by omega)]
      exact Nat.add_le_add_left (ih (start+1)) _
    · have z : R-(start+1) = 0 := by omega
      simpa [shellSum, show ¬start+1 ≤ R by omega, z, show R-start = 0 by omega]
        using ih (start+1)

private def tailBudget (s R : Nat) : Nat :=
  if R = 0 then scaleK*s/256 else scaleK*s/(512*R)

/-- Dimension-independent model mismatch in the doubled matrix grid. Taking the
floor of an upper bound is exact for the integer-valued row sum. -/
def uniformDelta (s R : Nat) : Int :=
  (widthAt s 0 : Int) + 2*(shellSum (widthAt s) 0 R : Int) + 2*(tailBudget s R : Int)

theorem beacon_delta {N i : Nat} (hi : i < N) (s R : Nat) :
    deltaRow (List.range N) s R i ≤ uniformDelta s R := by
  let js := List.range N
  let near := fun k => if k ≤ R then widthAt s k else 0
  let nearOff := fun k => if k = 0 then 0 else near k
  let far := fun j => if R < distance i j then (kernelBox s (distance i j)).2 else 0
  have hn : ((js.map (fun j => nearOff (distance i j))).sum) ≤
      2*shellSum (widthAt s) 0 R := by
    rw [show js = List.range N from rfl, show (fun j => nearOff (distance i j)) =
      (fun j => nearOff ((i-j)+(j-i))) from rfl, row_partition nearOff (by simp [nearOff]) hi]
    have ignoreZero : ∀ p n, shellSum nearOff p n = shellSum near p n := by
      intro p n
      induction n generalizing p with
      | zero => rfl
      | succ n ih => simp only [shellSum, nearOff, Nat.succ_ne_zero, if_false, ih]
    rw [ignoreZero, ignoreZero]
    have l := clipped_width (widthAt s) R 0 i
    have r := clipped_width (widthAt s) R 0 (N-1-i)
    simp only [Nat.sub_zero] at l r
    change shellSum near 0 i ≤ _ at l
    change shellSum near 0 (N-1-i) ≤ _ at r
    omega
  have hf : (js.map far).sum ≤ tailBudget s R := by
    by_cases h : R = 0
    · subst R
      have ht := canonical_off_budget (scaleK*s) _ (kernel_off_majorant s) hi
      have eq (j : Nat) : far j = (if i=j then 0 else (kernelBox s (distance i j)).2) := by
        by_cases e : i=j
        · simp [far, e, distance]
        · simp [far, e, distance, show 0 < (i-j)+(j-i) by omega]
      change (js.map far).sum ≤ scaleK*s/256
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 256)).mpr
      rw [funext eq, Nat.mul_comm]
      exact ht
    · have ht := canonical_row_tail (scaleK*s) _ (kernel_off_majorant s) hi R
      change (js.map far).sum ≤ _
      rw [tailBudget, if_neg h]
      apply (Nat.le_div_iff_mul_le (by omega : 0 < 512*R)).mpr
      rw [Nat.mul_comm]
      exact ht
  let single := fun j => if j=i then (widthAt s 0 : Int) else 0
  have eq₁ : total js single = (widthAt s 0 : Int) := by
    have h := dot_diag js (fun _ => 1) (widthAt s 0) i List.nodup_range
    simpa only [dot, Int.one_mul, Int.mul_one, if_pos (show i ∈ js from List.mem_range.mpr hi), single] using h
  have eq₂ : deltaRow js s R i = total js single +
      total js (fun j => (nearOff (distance i j) : Int)) + 2*total js (fun j => (far j : Int)) := by
    rw [← total_mul_left, ← total_add, ← total_add]
    apply total_congr
    intro j _
    have zh : (Int.ofNat (widthAt s (distance i j))) =
        (kernelBox s (distance i j)).2 - ((kernelBox s (distance i j)).1 : Int) :=
      Int.ofNat_sub (ordered_kernel s (distance i j))
    change (if distance i j ≤ R then _ else _) = _
    by_cases e : j=i
    · subst j; simpa [distance, nearOff, near, far, single] using zh.symm
    · have d : distance i j ≠ 0 := by dsimp [distance]; omega
      by_cases h : distance i j ≤ R
      · simp [single, e, nearOff, near, d, h, far, Nat.not_lt_of_ge h, ← zh]
      · simp [single, e, nearOff, near, d, h, far, Nat.lt_of_not_ge h]
  rw [eq₂, eq₁, total_nat_cast, total_nat_cast]
  have l := Int.ofNat_le.mpr hn
  have r := Int.ofNat_le.mpr hf
  simp only [Int.natCast_mul, Int.reduceNatCast] at l
  unfold uniformDelta
  omega

/-- Direct Beacon instantiation: the design bound receives no contraction or
matrix-error constants from the caller. Only the primitive interval, prior and
used observations remain as inputs. Coordinates are zero based. -/
theorem beacon_static {N j : Nat} (hj : j < N) (s R n : Nat) (hs : 0 < s)
    (M : Nat → Nat → Int) (x y : Nat → Int) (X η : Int) (hX : 0 ≤ X) (hη : 0 ≤ η)
    (boxes : ∀ i ∈ List.range N, ∀ k ∈ List.range N, inBox s M i k)
    (prior : ∀ i ∈ List.range N, mag (x i) ≤ X)
    (obs : ∀ i ∈ List.range N,
      weights (List.range N) (op (diag s) (nominal s R)) (fun k => if k=j then 1 else 0)
        (diag s) n i ≠ 0 → mag (dot (List.range N) (M i) x - y i) ≤ η) :
    let D := diag s
    let C := (6304775962688 : Int)*s
    let w := weights (List.range N) (op D (nominal s R)) (fun k => if k=j then 1 else 0) D n
    mag (D^n*x j - dot (List.range N) w y) ≤
      C^n * X + geometric D C n * (uniformDelta s R*X+η) := by
  let js := List.range N
  let unit := fun k => if k=j then (1:Int) else 0
  have inJ : j ∈ js := List.mem_range.mpr hj
  have dx : dot js unit x = x j := by
    have h := dot_diag js x 1 j List.nodup_range
    simpa only [dot, unit, Int.mul_comm, if_pos inJ, Int.mul_one, Int.one_mul] using h
  have mx : mass js unit = 1 := by
    have eq : mass js unit = total js unit := by
      apply total_congr
      intro i _
      dsimp [unit]
      split <;> decide
    have h := dot_diag js (fun _ => 1) 1 j List.nodup_range
    simpa only [eq, unit, dot, Int.one_mul, Int.mul_one, if_pos inJ] using h
  have delta (i : Nat) (hi : i ∈ js) :=
    Int.le_trans (box_delta_bound js s R i M (boxes i hi))
      (beacon_delta (List.mem_range.mp hi) s R)
  have z := Int.le_trans (total_nonneg js (fun k _ => mag_nonneg _)) (delta j inJ)
  have h := static_design_bound js List.nodup_range (nominal s R) M unit x y
    (diag s) (6304775962688*(s:Int)) X (uniformDelta s R) η n
    (by rw [diag_value]; omega) (by omega) hX z hη
    (fun i hi => (beacon_contraction (List.mem_range.mp hi) s R hs M (boxes i hi)).2.1)
    prior delta obs
  simpa only [dx, mx, Int.one_mul] using h


/-- Direct dynamic specialization. The input budget propagates the independent
state prior; no bounds on future true states are assumed. The receiver's nominal
trajectory uses the same concrete band-midpoint matrix as the static estimator. -/
theorem beacon_dynamic (N s R n : Nat) (hs : 0 < s) (M : Nat → Nat → Int)
    (x z u v : Nat → Nat → Int) (X U ζ : Int) (hX : 0 ≤ X)
    (boxes : ∀ i ∈ List.range N, ∀ k ∈ List.range N, inBox s M i k)
    (initial : ∀ i ∈ List.range N, mag (x 0 i) ≤ X)
    (zeroStart : ∀ i ∈ List.range N, z 0 i = 0)
    (forcing : ∀ t, t < n → ∀ i ∈ List.range N, mag (u t i) ≤ U)
    (budget : (6304775962688*(s:Int))*X + diag s*U ≤ diag s*X)
    (input : ∀ t, t < n → ∀ i ∈ List.range N, mag (u t i - v t i) ≤ ζ)
    (trueStep : ∀ t, t < n → ∀ i ∈ List.range N,
      diag s*x (t+1) i = dot (List.range N) (op (diag s) M i) (x t) + diag s*u t i)
    (nomStep : ∀ t, t < n → ∀ i ∈ List.range N,
      diag s*z (t+1) i = dot (List.range N) (op (diag s) (nominal s R) i) (z t) + diag s*v t i) :
    let D := diag s
    let C := (6304775962688 : Int)*s
    ∀ i ∈ List.range N, D^n * mag (x n i - z n i) ≤
      C^n * X + geometric D C n * (uniformDelta s R*X + D*ζ) := by
  let js := List.range N
  have hd : 0 < diag s := by rw [diag_value]; omega
  have contraction (i : Nat) (hi : i ∈ js) :=
    beacon_contraction (List.mem_range.mp hi) s R hs M (boxes i hi)
  have bounded (t : Nat) (ht : t ≤ n) := state_invariant js (op (diag s) M) x u (diag s) _ X U t hd hX
    (fun i hi => (contraction i hi).1) initial (fun t h => forcing t (by omega)) budget
    (fun t h => trueStep t (by omega))
  exact trajectory_error_bound js (nominal s R) M x z u v (diag s) _ X
    (uniformDelta s R) ζ n hd hX (fun i hi => (contraction i hi).2.1)
    (fun i hi => Int.le_trans (box_delta_bound js s R i M (boxes i hi))
      (beacon_delta (List.mem_range.mp hi) s R)) bounded zeroStart input trueStep nomStep

/-- One possible common refinement for a finite grid. Computation can use any
smaller common multiple of the denominators that actually occur. -/
def shellScale : Nat → Nat
  | 0 => 1
  | n+1 => shellScale n * (1024*(n+1)*(n+1))

private theorem shellScale_pos (n : Nat) : 0 < shellScale n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos ih (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega))

private theorem shellScale_clears {k n : Nat} (hk : 0 < k) (hn : k ≤ n) :
    1024*k*k ∣ shellScale n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : k = n+1
    · subst k; exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)

/-- Simultaneously clear every analytic far-box endpoint and any pre-existing
positive state-independent matrix denominator. Thus integer division in the
nominal midpoint cannot narrow the rational box at any offset used. -/
theorem common_exact_shell_grid (N den : Nat) (positive : 0 < den) :
    ∃ s, 0 < s ∧ den ∣ s ∧ ∀ k, 4 ≤ k → k ≤ N →
      (1024*k*k)*(kernelBox s k).2 = BeaconEvidence.scaleK*s := by
  refine ⟨den*shellScale N, Nat.mul_pos positive (shellScale_pos N),
    Nat.dvd_mul_right _ _, ?_⟩
  intro k hk hn
  have dvd : 1024*k*k ∣ BeaconEvidence.scaleK*(den*shellScale N) :=
    Nat.dvd_trans (shellScale_clears (by omega) hn)
      (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _))
  simp only [kernelBox, if_neg (by omega : ¬k<4)]
  rw [Nat.mul_comm (1024*k*k), Nat.div_mul_cancel dvd]

/-! ## Two-run influence bounds

The two runs may start from different states. The forcing discrepancy is indexed
by time; no independence between input coordinates or between runs is assumed.
All inequalities are on a common integer grid, so clearing finitely many rational
state/input denominators loses no precision. In particular the horizon may be 0.
-/

/-- Public absolute-value facts used by assurance clients. -/
theorem mag_nonnegative (x : Int) : 0 ≤ mag x := mag_nonneg x

theorem mag_triangle (x y : Int) : mag (x+y) ≤ mag x + mag y := mag_add x y

theorem mag_product (x y : Int) : mag (x*y) = mag x * mag y := mag_mul x y

theorem mag_nonnegative_eq {x : Int} (hx : 0 ≤ x) : mag x = x := mag_of_nonneg hx

theorem mag_bound {x b : Int} (lo : -b ≤ x) (hi : x ≤ b) : mag x ≤ b := mag_le lo hi

theorem mag_difference (x y : Int) : mag (x-y) ≤ mag x + mag y := mag_sub x y

/-- Numerator of an error envelope when each step adds a discrepancy K(t)/D.
The state-space error at time n is bounded by this numerator divided by D^n. -/
def perturbationNumerator (D C E : Int) (K : Nat → Int) : Nat → Int
  | 0 => E
  | n+1 => C * perturbationNumerator D C E K n + D^n * K n

/-- Same-model input discrepancies have state units, hence K(t)=D·ζ(t). -/
def pairedNumerator (D C E : Int) (ζ : Nat → Int) : Nat → Int :=
  perturbationNumerator D C E (fun t => D*ζ t)

theorem pairedNumerator_zero (D C E : Int) (ζ : Nat → Int) :
    pairedNumerator D C E ζ 0 = E := rfl

theorem pairedNumerator_succ (D C E : Int) (ζ : Nat → Int) (n : Nat) :
    pairedNumerator D C E ζ (n+1) = C*pairedNumerator D C E ζ n + D^(n+1)*ζ n := by
  simp only [pairedNumerator, perturbationNumerator, Int.pow_succ, Int.mul_assoc]

/-- General two-run bound for a common, possibly time-varying, linear operator.
Rows, inputs and starting states are primitive assumptions. A final influence
bound is derived, never supplied as an assumption. -/
theorem paired_trajectory_bound (is : List ι) (T : Nat → ι → ι → Int)
    (x z u v : Nat → ι → Int) (D C E : Int) (ζ : Nat → Int) (n : Nat)
    (hd : 0 < D)
    (rows : ∀ t, t < n → ∀ i ∈ is, mass is (T t i) ≤ C)
    (initial : ∀ i ∈ is, mag (x 0 i-z 0 i) ≤ E)
    (input : ∀ t, t < n → ∀ i ∈ is, mag (u t i-v t i) ≤ ζ t)
    (leftStep : ∀ t, t < n → ∀ i ∈ is,
      D*x (t+1) i = dot is (T t i) (x t) + D*u t i)
    (rightStep : ∀ t, t < n → ∀ i ∈ is,
      D*z (t+1) i = dot is (T t i) (z t) + D*v t i) :
    ∀ i ∈ is, D^n*mag (x n i-z n i) ≤ pairedNumerator D C E ζ n := by
  induction n with
  | zero => intro i hi; simpa [pairedNumerator, perturbationNumerator] using initial i hi
  | succ n ih =>
    intro i hi
    have prev := ih (fun t ht => rows t (by omega)) (fun t ht => input t (by omega))
      (fun t ht => leftStep t (by omega)) (fun t ht => rightStep t (by omega))
    let B := pairedNumerator D C E ζ n
    let a := dot is (T n i) (fun j => x n j-z n j)
    have hstep : D*(x (n+1) i-z (n+1) i) = a+D*(u n i-v n i) := by
      dsimp [a]
      rw [Int.mul_sub, leftStep n (by omega) i hi,
        rightStep n (by omega) i hi, dot_sub_right, Int.mul_sub]
      omega
    have h := mag_add a (D*(u n i-v n i))
    rw [← hstep, mag_mul, mag_mul, mag_of_nonneg (Int.le_of_lt hd)] at h
    have scaled := Int.mul_le_mul_of_nonneg_left
      (Int.le_trans h (Int.add_le_add (Int.le_refl _)
        (Int.mul_le_mul_of_nonneg_left (input n (by omega) i hi) (Int.le_of_lt hd))))
      (Int.pow_nonneg (m := n) (Int.le_of_lt hd))
    have sa := scaled_dot is (T n i) (fun j => x n j-z n j) (D^n) B
      (Int.pow_nonneg (Int.le_of_lt hd)) prev
    have bpos : 0 ≤ B := Int.le_trans
      (Int.mul_nonneg (Int.pow_nonneg (Int.le_of_lt hd)) (mag_nonneg _)) (prev i hi)
    have ca := Int.le_trans sa (Int.mul_le_mul_of_nonneg_right (rows n (by omega) i hi) bpos)
    change D^n*mag a ≤ C*B at ca
    rw [Int.mul_add, ← Int.mul_assoc, ← Int.pow_succ] at scaled
    apply Int.le_trans scaled
    rw [pairedNumerator_succ]
    exact Int.add_le_add ca (by simp only [Int.pow_succ, Int.mul_assoc]; exact Int.le_refl _)

/-- Different-model two-run bound. The discrepancy between operators is retained
explicitly as δ(t)·X(t), in addition to D·ζ(t). Neither contraction of the true
operator nor a small model mismatch is silently assumed. -/
theorem model_paired_bound (is : List ι) (T S : Nat → ι → ι → Int)
    (x z u v : Nat → ι → Int) (D C E : Int) (X δ ζ : Nat → Int) (n : Nat)
    (hd : 0 < D)
    (rows : ∀ t, t < n → ∀ i ∈ is, mass is (S t i) ≤ C)
    (initial : ∀ i ∈ is, mag (x 0 i-z 0 i) ≤ E)
    (state : ∀ t, t < n → ∀ i ∈ is, mag (x t i) ≤ X t)
    (difference : ∀ t, t < n → ∀ i ∈ is,
      mass is (fun j => T t i j-S t i j) ≤ δ t)
    (input : ∀ t, t < n → ∀ i ∈ is, mag (u t i-v t i) ≤ ζ t)
    (leftStep : ∀ t, t < n → ∀ i ∈ is,
      D*x (t+1) i = dot is (T t i) (x t) + D*u t i)
    (rightStep : ∀ t, t < n → ∀ i ∈ is,
      D*z (t+1) i = dot is (S t i) (z t) + D*v t i) :
    ∀ i ∈ is, D^n*mag (x n i-z n i) ≤
      perturbationNumerator D C E (fun t => δ t*X t+D*ζ t) n := by
  induction n with
  | zero => intro i hi; simpa [perturbationNumerator] using initial i hi
  | succ n ih =>
    intro i hi
    have prev := ih (fun t ht => rows t (by omega)) (fun t ht => state t (by omega))
      (fun t ht => difference t (by omega)) (fun t ht => input t (by omega))
      (fun t ht => leftStep t (by omega)) (fun t ht => rightStep t (by omega))
    let B := perturbationNumerator D C E (fun t => δ t*X t+D*ζ t) n
    let a := dot is (S n i) (fun j => x n j-z n j)
    let m := dot is (fun j => T n i j-S n i j) (x n)
    have hstep : D*(x (n+1) i-z (n+1) i) = a+m+D*(u n i-v n i) := by
      dsimp [a,m]
      rw [Int.mul_sub, leftStep n (by omega) i hi,
        rightStep n (by omega) i hi, dot_sub_right, dot_sub, Int.mul_sub]
      omega
    have h := mag_add (a+m) (D*(u n i-v n i))
    rw [← hstep, mag_mul, mag_mul, mag_of_nonneg (Int.le_of_lt hd)] at h
    have xpos : 0 ≤ X n := Int.le_trans (mag_nonneg _) (state n (by omega) i hi)
    have dm := Int.le_trans (bounded_dot is _ _ (X n) (state n (by omega)))
      (Int.mul_le_mul_of_nonneg_right (difference n (by omega) i hi) xpos)
    have sum := Int.add_le_add (Int.le_trans (mag_add a m)
      (Int.add_le_add (Int.le_refl _) dm))
      (Int.mul_le_mul_of_nonneg_left (input n (by omega) i hi) (Int.le_of_lt hd))
    have scaled := Int.mul_le_mul_of_nonneg_left (Int.le_trans h sum)
      (Int.pow_nonneg (m := n) (Int.le_of_lt hd))
    have sa := scaled_dot is (S n i) (fun j => x n j-z n j) (D^n) B
      (Int.pow_nonneg (Int.le_of_lt hd)) prev
    have bpos : 0 ≤ B := Int.le_trans
      (Int.mul_nonneg (Int.pow_nonneg (Int.le_of_lt hd)) (mag_nonneg _)) (prev i hi)
    have ca := Int.le_trans sa (Int.mul_le_mul_of_nonneg_right (rows n (by omega) i hi) bpos)
    change D^n*mag a ≤ C*B at ca
    rw [Int.add_assoc, Int.mul_add, ← Int.mul_assoc, ← Int.pow_succ] at scaled
    exact Int.le_trans scaled (Int.add_le_add ca (Int.le_refl _))

/-- Beacon specialization for two interventions on the same true plant. The
contraction constant is derived from the primitive kernel intervals. -/
theorem beacon_paired_bound (N s n : Nat) (hs : 0 < s) (M : Nat → Nat → Int)
    (x z u v : Nat → Nat → Int) (E : Int) (ζ : Nat → Int)
    (boxes : ∀ i ∈ List.range N, ∀ k ∈ List.range N, inBox s M i k)
    (initial : ∀ i ∈ List.range N, mag (x 0 i-z 0 i) ≤ E)
    (input : ∀ t, t < n → ∀ i ∈ List.range N, mag (u t i-v t i) ≤ ζ t)
    (leftStep : ∀ t, t < n → ∀ i ∈ List.range N,
      diag s*x (t+1) i = dot (List.range N) (op (diag s) M i) (x t) + diag s*u t i)
    (rightStep : ∀ t, t < n → ∀ i ∈ List.range N,
      diag s*z (t+1) i = dot (List.range N) (op (diag s) M i) (z t) + diag s*v t i) :
    ∀ i ∈ List.range N, (diag s)^n*mag (x n i-z n i) ≤
      pairedNumerator (diag s) (6304775962688*(s:Int)) E ζ n := by
  exact paired_trajectory_bound (List.range N) (fun _ => op (diag s) M)
    x z u v (diag s) _ E ζ n (by rw [diag_value]; omega)
    (fun _ _ i hi => (beacon_contraction (List.mem_range.mp hi) s 0 hs M (boxes i hi)).1)
    initial input leftStep rightStep

/-- Different-model Beacon specialization with arbitrary initial discrepancy
and time-dependent input discrepancy. The true-state bound is propagated by
`state_invariant`; it is not an assumption about all future states. -/
theorem beacon_model_paired_bound (N s R n : Nat) (hs : 0 < s)
    (M : Nat → Nat → Int) (x z u v : Nat → Nat → Int)
    (E X U : Int) (ζ : Nat → Int) (hX : 0 ≤ X)
    (boxes : ∀ i ∈ List.range N, ∀ k ∈ List.range N, inBox s M i k)
    (prior : ∀ i ∈ List.range N, mag (x 0 i) ≤ X)
    (initial : ∀ i ∈ List.range N, mag (x 0 i-z 0 i) ≤ E)
    (forcing : ∀ t, t < n → ∀ i ∈ List.range N, mag (u t i) ≤ U)
    (budget : (6304775962688*(s:Int))*X+diag s*U ≤ diag s*X)
    (input : ∀ t, t < n → ∀ i ∈ List.range N, mag (u t i-v t i) ≤ ζ t)
    (leftStep : ∀ t, t < n → ∀ i ∈ List.range N,
      diag s*x (t+1) i = dot (List.range N) (op (diag s) M i) (x t) + diag s*u t i)
    (rightStep : ∀ t, t < n → ∀ i ∈ List.range N,
      diag s*z (t+1) i = dot (List.range N) (op (diag s) (nominal s R) i) (z t) + diag s*v t i) :
    ∀ i ∈ List.range N, (diag s)^n*mag (x n i-z n i) ≤
      perturbationNumerator (diag s) (6304775962688*(s:Int)) E
        (fun t => uniformDelta s R*X+diag s*ζ t) n := by
  let js := List.range N
  have hd : 0 < diag s := by rw [diag_value]; omega
  have contraction (i : Nat) (hi : i ∈ js) :=
    beacon_contraction (List.mem_range.mp hi) s R hs M (boxes i hi)
  have bounded (t : Nat) (ht : t < n) := state_invariant js (op (diag s) M) x u
    (diag s) _ X U t hd hX (fun i hi => (contraction i hi).1) prior
    (fun t h => forcing t (by omega)) budget (fun t h => leftStep t (by omega))
  apply model_paired_bound js (fun _ => op (diag s) M)
    (fun _ => op (diag s) (nominal s R)) x z u v (diag s) _ E
    (fun _ => X) (fun _ => uniformDelta s R) ζ n hd
    (fun _ _ i hi => (contraction i hi).2.1) initial bounded
  · intro _ _ i hi
    have eq : (fun j => op (diag s) M i j-op (diag s) (nominal s R) i j) =
        (fun j => nominal s R i j-M i j) := by
      funext j
      dsimp [op]
      omega
    rw [eq]
    exact Int.le_trans (box_delta_bound js s R i M (boxes i hi))
      (beacon_delta (List.mem_range.mp hi) s R)
  · exact input
  · exact leftStep
  · exact rightStep

/-- Constant-input envelopes have the same geometric expression as the older
zero-start trajectory estimate, but retain arbitrary initial discrepancies. -/
theorem pairedNumerator_constant (D C E ζ : Int) (n : Nat) :
    pairedNumerator D C E (fun _ => ζ) n = C^n*E+geometric D C n*(D*ζ) := by
  induction n with
  | zero => simp [pairedNumerator, perturbationNumerator, geometric]
  | succ n ih =>
    rw [pairedNumerator_succ, ih, geometric_reverse, Int.pow_succ]
    simp only [Int.pow_succ, Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm,
      Int.mul_left_comm, Int.add_assoc]

/-- Simultaneous omissions must consume their summed forcing budget. This
identity provides a compositional upper bound even when the omitted mechanisms
are correlated; it does not assert that the independent maxima are attainable. -/
theorem pairedNumerator_add (D C E F : Int) (ζ ξ : Nat → Int) (n : Nat) :
    pairedNumerator D C (E+F) (fun t => ζ t+ξ t) n =
      pairedNumerator D C E ζ n+pairedNumerator D C F ξ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pairedNumerator_succ, ih, Int.mul_add]
    omega

/-- A larger admissible forcing budget cannot make this envelope smaller. -/
theorem pairedNumerator_mono (D C E F : Int) (ζ ξ : Nat → Int) (n : Nat)
    (hd : 0 ≤ D) (hc : 0 ≤ C) (he : E ≤ F)
    (hz : ∀ t, t < n → ζ t ≤ ξ t) :
    pairedNumerator D C E ζ n ≤ pairedNumerator D C F ξ n := by
  induction n with
  | zero => exact he
  | succ n ih =>
    rw [pairedNumerator_succ, pairedNumerator_succ]
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left
      (ih (fun t ht => hz t (by omega))) hc)
      (Int.mul_le_mul_of_nonneg_left (hz n (by omega)) (Int.pow_nonneg hd))

end ResponsibilityOS.ObservationClosure
