import Std

/-! Finite evidence for the four-pulse example (report §§3–4).
    Integer inequalities encode rational inequalities after clearing positive
    denominators. The kernel's analytic integration bounds are inputs to this module. -/

namespace ResponsibilityOS.BeaconEvidence

/-- Off-diagonal terms (matrix entry, signal coefficient), with signs. -/
def mixedSum : List (Int × Int) → Int
  | [] => 0
  | (a, x) :: rest => a * x + mixedSum rest

def mixedWeight : List (Int × Int) → Nat
  | [] => 0
  | (a, _) :: rest => a.natAbs + mixedWeight rest

theorem mixedSum_bound (terms : List (Int × Int)) (peak : Nat)
    (h : ∀ p ∈ terms, Int.natAbs p.2 ≤ peak) :
    (mixedSum terms).natAbs ≤ mixedWeight terms * peak := by
  induction terms with
  | nil => simp [mixedSum, mixedWeight]
  | cons p rest ih =>
    rcases p with ⟨a, x⟩
    have hx := h (a, x) (by simp)
    have hr := ih (fun p hp => h p (by simp [hp]))
    calc
      (mixedSum ((a, x) :: rest)).natAbs
        ≤ (a*x).natAbs + (mixedSum rest).natAbs := Int.natAbs_add_le _ _
      _ ≤ a.natAbs * peak + mixedWeight rest * peak := by
        rw [Int.natAbs_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ hx) hr
      _ = mixedWeight ((a, x) :: rest) * peak := by simp [mixedWeight, Nat.add_mul]

private theorem diagonal_control (a x : Int) (terms : List (Int × Int))
    (hpeak : ∀ p ∈ terms, Int.natAbs p.2 ≤ x.natAbs) :
    a.natAbs*x.natAbs ≤ (a*x + mixedSum terms).natAbs + mixedWeight terms*x.natAbs := by
  have rev := Int.natAbs_sub_le (a*x + mixedSum terms) (mixedSum terms)
  rw [Int.add_sub_cancel, Int.natAbs_mul] at rev
  exact Nat.le_trans rev (Nat.add_le_add_left (mixedSum_bound terms _ hpeak) _)

/-- For any finite row attaining the peak coefficient, diagonal dominance bounds
    the actual signed observation. Matrix and signal can use separate common scales. -/
theorem peak_row_bound (a x : Int) (terms : List (Int × Int)) (margin : Nat)
    (hpeak : ∀ p ∈ terms, Int.natAbs p.2 ≤ x.natAbs)
    (hgap : margin + mixedWeight terms ≤ a.natAbs) :
    margin * x.natAbs ≤ (a*x + mixedSum terms).natAbs := by
  have h := Nat.mul_le_mul_right x.natAbs hgap
  rw [Nat.add_mul] at h
  have hd := diagonal_control a x terms hpeak
  omega

/-- Report §3.2: a diagonal of at least 1/100 and total cross-weight of at
    most 1/256 give a 39/6400 margin, for any finite number of cross terms. -/
theorem uniform_row_margin (scale : Nat) (a x : Int) (terms : List (Int × Int))
    (hpeak : ∀ p ∈ terms, Int.natAbs p.2 ≤ x.natAbs)
    (hdiag : scale ≤ 100 * a.natAbs)
    (hcross : 256 * mixedWeight terms ≤ scale) :
    39 * scale * x.natAbs ≤ 6400 * (a*x + mixedSum terms).natAbs := by
  have gap : 39 * scale + 6400 * mixedWeight terms ≤ 6400 * a.natAbs := by omega
  have h := Nat.mul_le_mul_right x.natAbs gap
  simp only [Nat.add_mul, Nat.mul_assoc] at h ⊢
  have hd := diagonal_control a x terms hpeak
  omega

/-- A finite inverse-error estimate. The first list multiplies the off-diagonal
    matrix entries by coefficient errors; the second multiplies matrix errors
    by nominal coefficients. The row identity is M*(x-x̂)=noise+(M_mid-M)*x̂.
    All inputs use common positive denominators within each quantity. -/
theorem reconstruction_error (a dx noise : Int) (off mismatch : List (Int × Int))
    (margin radius nominalPeak noiseBound : Nat)
    (hpeak : ∀ p ∈ off, Int.natAbs p.2 ≤ dx.natAbs)
    (hgap : margin + mixedWeight off ≤ a.natAbs)
    (hnom : ∀ p ∈ mismatch, Int.natAbs p.2 ≤ nominalPeak)
    (hwidth : mixedWeight mismatch ≤ radius)
    (hnoise : noise.natAbs ≤ noiseBound)
    (hrow : a*dx + mixedSum off = noise + mixedSum mismatch) :
    margin * dx.natAbs ≤ noiseBound + radius * nominalPeak := by
  have lower := peak_row_bound a dx off margin hpeak hgap
  rw [hrow] at lower
  have mix := Nat.le_trans (mixedSum_bound mismatch nominalPeak hnom)
    (Nat.mul_le_mul_right nominalPeak hwidth)
  exact Nat.le_trans lower (Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add hnoise mix))

/-- A nonzero peak cannot yield zero in this row when the certified margin is positive. -/
theorem nonzero_peak_detected (a x : Int) (terms : List (Int × Int)) (margin : Nat)
    (hpeak : ∀ p ∈ terms, Int.natAbs p.2 ≤ x.natAbs)
    (hgap : margin + mixedWeight terms ≤ a.natAbs)
    (hm : 0 < margin) (hx : 0 < x.natAbs) : a*x + mixedSum terms ≠ 0 := by
  have lower := peak_row_bound a x terms margin hpeak hgap
  have pos := Nat.mul_pos hm hx
  intro zero
  simp [zero] at lower
  omega

/-- Frozen finite input from Python's enclose_kernel. Units are 10⁻¹⁴.
    At offset 128*k select the k-th interval. -/
def kernelTable : List (Nat × Nat) :=
  [(16392061235604, 21915587198292), (1937004792, 2044928333),
   (484835270, 513169188), (215576176, 230039366)]

def scaleK : Nat := 100000000000000
def rowMargin : Nat := 16387458209750
def widthSum : Nat := 5523770143688

private def pulses : List (Fin 4) := [0, 1, 2, 3]

private def entry (i j : Fin 4) : Nat × Nat :=
  kernelTable.getD ((i.val - j.val) + (j.val - i.val)) (0, 0)

private def cross (i : Fin 4) : Nat :=
  (pulses.map (fun j => if i = j then 0 else (entry i j).2)).sum

private def width (i : Fin 4) : Nat :=
  (pulses.map (fun j => (entry i j).2 - (entry i j).1)).sum

/-- Both extrema occur in an inner row. widthSum is twice the uncertainty
    radius in units 10⁻¹⁴, since the nominal matrix uses entry midpoints. -/
theorem four_row_bounds :
    (∀ i j : Fin 4, (entry i j).1 ≤ (entry i j).2) ∧
    (∀ i : Fin 4, rowMargin + cross i ≤ (entry i i).1 ∧ width i ≤ widthSum) ∧
    rowMargin + cross 1 = (entry 1 1).1 ∧ width 1 = widthSum ∧
    rowMargin * 400000000000 = 65549832839 * scaleK := by decide

/-- Midpoint solution numerators, expressed with one positive denominator. -/
def solutionDen : Int := 430697105562730866390394674536971819623168108086157981
def solutionNum (i : Fin 4) : Int :=
  ([224818384781242422013630615020468159180148000000000000,
    3 * 149904241235093393709829411798352979332128000000000000,
    -(3 * 37494567595258616620039621558826953809688000000000000),
    -2639036627167679948941054519049619778000000000000] : List Int).getD i.val 0

private def midpointProduct (i : Fin 4) : Int :=
  (pulses.map (fun j => ((entry i j).1 + (entry i j).2 : Nat) * solutionNum j)).sum

private def measurement20 (i : Fin 4) : Int :=
  ([2, 4, -1, 0] : List Int).getD i.val 0

/-- Check M_mid*xhat=y and the max coefficient directly, by cross multiplication.
    This checks the solution irrespective of how Python performed elimination. -/
theorem four_midpoint_solution :
    0 < solutionDen ∧ 0 < solutionNum 1 ∧
    (∀ i : Fin 4, 20 * midpointProduct i =
      measurement20 i * (2 * (scaleK : Int) * solutionDen)) ∧
    (∀ i : Fin 4, (solutionNum i).natAbs ≤ (solutionNum 1).natAbs) := by decide

/-- Exact rational endpoints printed by the accompanying Python program. -/
def intervalDen : Int := 28232123273878145320236014231134312501552329456643539864295738059
def lowerNum : Int := 9596309266439655299408958931945521115168447983036860423600000000
def upperNum : Int := 19877305816649189392049002256223379680393041391523483576400000000

/-- Delta=(1/1000 + widthSum/(2*scaleK)*||xhat||)/(rowMargin/scaleK).
    The following quantities encode xhat[0] ± delta over a common denominator. -/
def enclosureDen : Int := 2000 * solutionDen * (rowMargin : Int)
def centerNum : Int := 2000 * (rowMargin : Int) * solutionNum 0
def errorNum : Int :=
  2 * (scaleK : Int) * solutionDen + 1000 * (widthSum : Int) * solutionNum 1

theorem four_error_arithmetic :
    0 < enclosureDen ∧ 0 < intervalDen ∧ 0 ≤ errorNum ∧
    (centerNum - errorNum) * intervalDen = lowerNum * enclosureDen ∧
    (centerNum + errorNum) * intervalDen = upperNum * enclosureDen ∧
    339 * intervalDen ≤ 1000 * lowerNum ∧
    lowerNum ≤ upperNum ∧ 1000 * upperNum ≤ 705 * intervalDen := by decide

private theorem cancel_positive_factor {a b f : Int} (hf : 0 < f)
    (h : f*a ≤ f*b) : a ≤ b :=
  Int.le_of_not_gt fun bad => Int.not_le_of_gt (Int.mul_lt_mul_of_pos_left bad hf) h

private theorem enclosure_of_radius
    (t h c radius factor lo hi common n d : Int) (ht : 0 ≤ t) (hf : 0 < factor)
    (hc : t*h = factor*common) (hl : t*c-radius = factor*lo)
    (hu : t*c+radius = factor*hi)
    (budget : t * ((h*n-c*d).natAbs : Int) ≤ radius*d) :
    lo*d ≤ common*n ∧ common*n ≤ hi*d := by
  have up := Int.le_trans (Int.mul_le_mul_of_nonneg_left (Int.le_natAbs (a := h*n-c*d)) ht) budget
  have minus := Int.le_natAbs (a := -(h*n-c*d))
  rw [Int.natAbs_neg] at minus
  have down := Int.le_trans (Int.mul_le_mul_of_nonneg_left minus ht) budget
  rw [Int.mul_neg] at down
  simp only [Int.mul_sub, ← Int.mul_assoc] at up down
  have low : (t*c-radius)*d ≤ (t*h)*n := by rw [Int.sub_mul]; omega
  have high : (t*h)*n ≤ (t*c+radius)*d := by rw [Int.add_mul]; omega
  rw [hl, hc, Int.mul_assoc, Int.mul_assoc] at low
  rw [hu, hc, Int.mul_assoc, Int.mul_assoc] at high
  exact ⟨cancel_positive_factor hf low, cancel_positive_factor hf high⟩

/-- Any rational coefficient n/d meeting the certified error budget lies in
    the exact exported interval. The absolute error is written in units of
    1/(solutionDen*d); d can be any positive common denominator. -/
theorem four_coefficient_enclosure (n d : Int) (_hd : 0 < d)
    (herror : 2000 * (rowMargin : Int) *
        ((solutionDen*n - solutionNum 0*d).natAbs : Int) ≤ errorNum*d) :
    lowerNum*d ≤ intervalDen*n ∧ intervalDen*n ≤ upperNum*d := by
  exact enclosure_of_radius (2000 * (rowMargin : Int)) solutionDen (solutionNum 0)
    errorNum 500000 lowerNum upperNum intervalDen n d
    (by decide) (by decide) (by decide) (by decide) (by decide) herror

inductive Review where
  | nonApplicable | required | hold
  deriving Repr, DecidableEq

/-- Common positive denominator for the interval and threshold is implicit.
    A strict policy x>b puts equality on the non-applicable side. -/
def classify (lo hi b : Int) : Review :=
  if hi ≤ b then .nonApplicable else if b < lo then .required else .hold

theorem decision_sound (lo hi b x : Int) (hl : lo ≤ x) (hu : x ≤ hi) :
    (classify lo hi b = .nonApplicable → x ≤ b) ∧
    (classify lo hi b = .required → b < x) := by
  unfold classify
  split <;> rename_i h
  · simp; omega
  · split <;> simp_all <;> omega

/-- Hold means the interval by itself admits values on both sides. This does not
    assert that both endpoints are realizable signals for a particular apparatus. -/
theorem hold_iff (lo hi b : Int) :
    classify lo hi b = .hold ↔ lo ≤ b ∧ b < hi := by
  unfold classify
  split <;> rename_i h
  · simp; omega
  · split <;> simp_all <;> omega

/-- Both the original rational interval and its exported conservative rounding
    give the same three decisions as the explicitly specified Python rule. -/
theorem four_pulse_thresholds :
    let exact (b : Int) := classify (1000 * lowerNum) (1000 * upperNum) (b * intervalDen)
    let rounded (b : Int) := classify 339 705 b
    (exact 800 = .nonApplicable ∧ exact 600 = .hold ∧ exact 250 = .required) ∧
    (rounded 800 = .nonApplicable ∧ rounded 600 = .hold ∧ rounded 250 = .required) := by decide

structure History where
  authority : Bool
  effect : Bool
  live : Bool
  deriving Repr, DecidableEq

/-- The numerical evidence and other requirements are fixed as in the eight-history test. -/
def numericalRecord (_ : History) : Review := classify 339 705 800

def canFinalize (h : History) : Bool := h.authority && h.effect && h.live

inductive Field where
  | authority | effect | live
  deriving Repr, DecidableEq

def visibleWithout (f : Field) (h : History) : Bool × Bool :=
  match f with
  | .authority => (h.effect, h.live)
  | .effect => (h.authority, h.live)
  | .live => (h.authority, h.effect)

private def allTrue : History := ⟨true, true, true⟩
private def missing : Field → History
  | .authority => ⟨false, true, true⟩
  | .effect => ⟨true, false, true⟩
  | .live => ⟨true, true, false⟩

/-- No decoder can decide new finalization for all histories after any one
    field is forgotten, even when supplied with the unchanged numerical record. -/
theorem no_decoder_after_omission (f : Field)
    (decode : Review → (Bool × Bool) → Bool) :
    ¬ ∀ h : History, decode (numericalRecord h) (visibleWithout f h) = canFinalize h := by
  intro correct
  have yes := correct allTrue
  have no := correct (missing f)
  cases f <;> simp [numericalRecord, visibleWithout, allTrue, missing, canFinalize] at yes no <;> simp_all

/-- Eight distinct and exhaustive answer profiles collapse to one numerical verdict. -/
def histories : List History :=
  [⟨false,false,false⟩, ⟨false,false,true⟩, ⟨false,true,false⟩, ⟨false,true,true⟩,
   ⟨true,false,false⟩, ⟨true,false,true⟩, ⟨true,true,false⟩, ⟨true,true,true⟩]

theorem profiles_exhaustive (h : History) : h ∈ histories := by
  obtain ⟨a, e, v⟩ := h
  cases a <;> cases e <;> cases v <;> decide

theorem profiles_cardinality :
    histories.length = 8 ∧ histories.Nodup ∧
    (histories.map numericalRecord).eraseDups = [.nonApplicable] := by decide

/-- Recovering all three answers forces any encoding to distinguish all histories.
    The one current yes/no verdict by itself requires fewer distinctions. -/
theorem full_answers_separate {E : Type} (encode : History → E)
    (readAuthority readEffect readLive : E → Bool)
    (ha : ∀ h, readAuthority (encode h) = h.authority)
    (he : ∀ h, readEffect (encode h) = h.effect)
    (hv : ∀ h, readLive (encode h) = h.live)
    {left right : History} (same : encode left = encode right) : left = right := by
  have a := (ha left).symm.trans ((congrArg readAuthority same).trans (ha right))
  have e := (he left).symm.trans ((congrArg readEffect same).trans (he right))
  have v := (hv left).symm.trans ((congrArg readLive same).trans (hv right))
  cases left; cases right; simp_all

end ResponsibilityOS.BeaconEvidence
