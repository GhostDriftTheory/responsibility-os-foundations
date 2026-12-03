import ResponsibilityOS.FourPulseRecovery
import ResponsibilityOS.EvidenceDecoding
import ResponsibilityOS.ResponsibilityHandoff
import ResponsibilityOS.ObligationLineage

/-! # Using the §3 interval at a §5 handoff

Stage ③ exports an interval for a coefficient. A policy explicitly declares
which keys require that coefficient to exceed 4/5. Stage ④ may then omit those
keys while the evidence is live. Withdrawal restores possibilities in the base
model. All inequalities below are exact for rationals of any positive denominator.
-/

namespace ResponsibilityOS.Integration
open BeaconEvidence EvidenceDecoding Handoff

/-- The rational x/d satisfies the measured (unrounded) interval. -/
def compatibleWithObservation (x d : Int) : Prop :=
  lowerNum * d ≤ x * intervalDen ∧ x * intervalDen ≤ upperNum * d

/-- Eligibility for a key whose base-model domain is (4/5, 1].
Withdrawal removes exactly the measured interval restriction. -/
def highKeyPossible (withdrawn : Bool) : Prop :=
  ∃ x d : Int, 0 < d ∧ 800 * d < 1000 * x ∧ x ≤ d ∧
    (withdrawn = false → compatibleWithObservation x d)

theorem observation_upper (x d : Int) (hd : 0 < d)
    (hx : compatibleWithObservation x d) : 1000 * x ≤ 705 * d := by
  obtain ⟨_, pos, _, _, _, _, _, hi⟩ := four_error_arithmetic
  have left := Int.mul_le_mul_of_nonneg_left hx.2 (by decide : (0 : Int) ≤ 1000)
  have right := Int.mul_le_mul_of_nonneg_right hi (Int.le_of_lt hd)
  have bound : (1000*x)*intervalDen ≤ (705*d)*intervalDen := calc
    (1000*x)*intervalDen = 1000*(x*intervalDen) := Int.mul_assoc _ _ _
    _ ≤ 1000*(upperNum*d) := left
    _ = (1000*upperNum)*d := (Int.mul_assoc _ _ _).symm
    _ ≤ (705*intervalDen)*d := right
    _ = (705*d)*intervalDen := by ac_rfl
  exact Int.le_of_mul_le_mul_right bound pos

/-- For the four-pulse rational model, the entry bounds and the four noise
checks exclude the high-domain key. Matrix and state have independent, arbitrary
positive common scales. Matrix entries in physical units are A/(10^14*s). -/
theorem signal_obeys_exported_bound (s : Nat) (hs : 0 < s)
    (A : Fin 4 → Fin 4 → Int) (x : Fin 4 → Int) (d : Nat) (hd : 0 < d)
    (box : ∀ i j, ((FourPulseRecovery.bounds i j).1 : Int) * s ≤ A i j ∧
                   A i j ≤ ((FourPulseRecovery.bounds i j).2 : Int) * s)
    (noise : ∀ i, (FourPulseRecovery.measurement i - 100000000000)*((s*d : Nat) : Int) ≤
                    FourPulseRecovery.observation A x i ∧
                  FourPulseRecovery.observation A x i ≤
                    (FourPulseRecovery.measurement i + 100000000000)*((s*d : Nat) : Int)) :
    1000 * x 0 ≤ 705 * (d : Int) ∧ ¬ (800 * (d : Int) < 1000 * x 0) := by
  have h := FourPulseRecovery.from_rational_entry_boxes s hs A x d hd box noise
  have live : compatibleWithObservation (x 0) d := by
    simpa only [compatibleWithObservation, Int.mul_comm intervalDen (x 0)] using h
  have upper := observation_upper (x 0) d (by omega) live
  exact ⟨upper, by omega⟩

/-- The exclusion and the returning witness use the same key policy. -/
theorem highKeyPossible_iff_withdrawn (w : Bool) :
    highKeyPossible w ↔ w = true := by
  cases w with
  | false =>
    constructor
    · rintro ⟨x, d, hd, high, _, live⟩
      have bound := observation_upper x d hd (live rfl)
      omega
    · intro impossible; cases impossible
  | true =>
    constructor
    · intro _; rfl
    · intro _
      exact ⟨1, 1, by decide, by decide, by decide, by simp⟩

/-- For the two selected high-domain keys in the stronger §5.1 example, the left
case that appears in the compressed model is present exactly when the coefficient
policy permits it. This covers both the live and the withdrawn state. -/
theorem high_keys_match_handoff (w : Bool) (k : Example.Key) (hk : k = 0 ∨ k = 1) :
    let active := if w then Example.afterWithdrawal else Example.beforeWithdrawal
    Example.leftLoad k ∈ active.flatMap (Example.leftRows k) ↔ highKeyPossible w := by
  rw [highKeyPossible_iff_withdrawn]
  rcases hk with rfl | rfl <;> cases w <;> decide

/-- The profile ordering in the independent information argument matches the
ordering of the concrete key/load tables used to compute the handoff verdict. -/
def exampleProfile : TwoHigh → Example.Profile
  | .k01 => 0 | .k02 => 1 | .k03 => 2 | .k12 => 3 | .k13 => 4 | .k23 => 5

theorem response_agrees (p : TwoHigh) (k : Fin 4) :
    Example.response (exampleProfile p) k = some (!(highAt p k)) := by
  rw [Example.singleton_reads_profile]
  have agree : ∀ i : Fin 4, Example.isHigh (exampleProfile p) i = highAt p i := by
    cases p <;> decide
  rw [agree]

/-- Two bits cannot encode the actual keyed post-withdrawal verdicts. The receiver
knows the key, the threshold policy, and which observations were withdrawn. -/
theorem actual_responses_need_three_bits :
    ¬ ∃ (encode : TwoHigh → Fin 4) (decode : Fin 4 → Fin 4 → Option Bool),
      ∀ p k, decode (encode p) k = Example.response (exampleProfile p) k := by
  rintro ⟨encode, decode, h⟩
  apply twoBits_insufficient (fun _ => 0)
  refine ⟨encode, fun code k => (decode code k).getD false, ?_⟩
  intro p k
  simp [h, response_agrees, singletonAnswer_eq]

theorem three_bits_answer_actual_queries (p : TwoHigh) (k : Fin 4) :
    (decodeThree (encodeThree p)).map (fun profile => !(highAt profile k)) =
      Example.response (exampleProfile p) k := by
  rw [threeBits_suffice, response_agrees]
  rfl

private def zeroPartner {K M : Type} : Buckets K M := fun _ _ => [0]

private theorem zero_max (k : K) (first : M) (rest : List M) :
    groupMaximum (summarize (zeroPartner : Buckets K M) k) (first :: rest) = some 0 := by
  induction rest generalizing first with
  | nil => rfl
  | cons a rest ih =>
    change heavier (some 0) (groupMaximum _ (a :: rest)) = some 0
    rw [ih]
    rfl

/-- A zero-contribution partner makes an individual local upper bound (or its
emptiness) observable through the very same composition as a normal handoff. -/
theorem zero_probe_reads_local {K M : Type} (rows : Buckets K M) (k : K) (active : List M) :
    certificateUpper (summarize rows) (summarize zeroPartner) [k] active =
      groupMaximum (summarize rows k) active := by
  cases active with
  | nil => rfl
  | cons a rest =>
    change heavier (addLoads _ (groupMaximum (summarize zeroPartner k) (a :: rest))) none = _
    rw [zero_max]
    cases groupMaximum (summarize rows k) (a :: rest) <;> simp [heavier, addLoads]

private theorem threshold_queries_separate (u v : Option Int)
    (same : ∀ t, upperVerdict t u = upperVerdict t v) : u = v := by
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some b => simpa [upperVerdict] using same b
  | some a =>
    cases v with
    | none => simpa [upperVerdict] using same a
    | some b =>
      have ab := same a
      have ba := same b
      simp [upperVerdict] at ab ba
      exact congrArg some (Int.le_antisymm ba ab)

/-- Proposition 4 converse: for a fixed key and permissible withdrawal state the
local upper bound (including absence) is precisely what singleton threshold
queries with a neutral partner distinguish. -/
theorem local_upper_iff_same_probes {K M : Type} (left right : Buckets K M) (k : K)
    (active : List M) :
    groupMaximum (summarize left k) active = groupMaximum (summarize right k) active ↔
    ∀ t, upperVerdict t (certificateUpper (summarize left) (summarize zeroPartner) [k] active) =
         upperVerdict t (certificateUpper (summarize right) (summarize zeroPartner) [k] active) := by
  simp only [zero_probe_reads_local]
  constructor
  · intro h t; rw [h]
  · exact threshold_queries_separate _ _

/-- Both the direct semantics and its finite certificate use the same boundary gate.
Even an arbitrarily favorable numeric upper bound cannot authorize a new closure
when the triggered resource check has failed or is pending. -/
theorem resource_block_survives_handoff (upper : Option Int) (limit : Int)
    (attributed authorized executed effect openDuty : Bool) (b : Lineage.Boundary)
    (epoch : b.epochChanged = true) (linked : b.linkedResource = true)
    (scope : b.scopeChanged = true) (status : b.resourceStatus ≠ .pass) :
    (certificateStages limit upper
      (policyGates attributed authorized executed effect openDuty b.resourceReady)).closure ≠
      some true := by
  have blocked :=
    Lineage.recheck_blocks_finalization b (attributed && authorized) executed effect openDuty
      epoch linked scope status
  change (attributed && authorized && executed && effect && !openDuty && b.resourceReady) = false
    at blocked
  cases upper <;> simp [certificateStages, upperVerdict, policyGates, blocked]

/-- The §5.1 separating pair in execution units of 1/4. All other requirements hold. -/
def exampleStages (p : Example.Profile) (withdrawn : Bool) : Stages (Option Bool) :=
  let active := if withdrawn then Example.afterWithdrawal else Example.beforeWithdrawal
  let b : Lineage.Boundary := ⟨false, true, true, .pending⟩
  certificateStages 3
    (certificateUpper (summarize Example.leftRows) (summarize (Example.rightRows p))
      Example.keys active)
    (policyGates true true true true false b.resourceReady)

theorem live_and_withdrawn_finalization :
    (¬highKeyPossible false) ∧ highKeyPossible true ∧
    Example.currentRows 3 = Example.currentRows 1 ∧
    (exampleStages 3 false).closure = some true ∧ (exampleStages 1 false).closure = some true ∧
    (exampleStages 3 true).closure = some false ∧ (exampleStages 1 true).closure = some true := by
  refine ⟨fun h => Bool.noConfusion ((highKeyPossible_iff_withdrawn false).mp h),
    (highKeyPossible_iff_withdrawn true).mpr rfl, Example.same_current_rows, ?_⟩
  decide

private theorem keyed_upper_dominates (keys : List K) (f : K → Option Int)
    {k : K} {u : Int} (present : k ∈ keys) (localUpper : f k = some u) :
    ∃ v, groupMaximum f keys = some v ∧ u ≤ v := by
  induction keys with
  | nil => simp at present
  | cons x xs ih =>
    rcases List.mem_cons.mp present with e | hin
    · subst x
      cases rest : groupMaximum f xs with
      | none => exact ⟨u, by simp [groupMaximum,localUpper,rest,heavier], Int.le_refl _⟩
      | some v =>
        by_cases h : u ≤ v
        · exact ⟨v, by simp [groupMaximum,localUpper,rest,heavier,h],h⟩
        · exact ⟨u, by simp [groupMaximum,localUpper,rest,heavier,h], Int.le_refl _⟩
    · obtain ⟨v,hrest,hu⟩ := ih hin
      cases hx : f x with
      | none => exact ⟨v, by simp [groupMaximum,hx,hrest,heavier], hu⟩
      | some w =>
        by_cases h : w ≤ v
        · exact ⟨v, by simp [groupMaximum,hx,hrest,heavier,h],hu⟩
        · exact ⟨w, by simp [groupMaximum,hx,hrest,heavier,h],by omega⟩

/-- For any actual pair, its key must be retained and both local bounds must
cover its contributions. Correlations may exclude combinations. An empty or
unknown key cannot stand for a real pair without these witnesses. -/
theorem conservative_keyed_bound {K M : Type} (left right : Certificate K M)
    (keys : List K) (active : List M) (k : K) (a b u v : Int)
    (present : k ∈ keys) (hl : groupMaximum (left k) active = some u)
    (hr : groupMaximum (right k) active = some v) (ha : a ≤ u) (hb : b ≤ v) :
    ∃ upper, certificateUpper left right keys active = some upper ∧ a+b ≤ upper := by
  let f := fun key => addLoads (groupMaximum (left key) active) (groupMaximum (right key) active)
  obtain ⟨upper, h, hu⟩ := keyed_upper_dominates keys f present
    (show f k = some (u+v) by simp [f,hl,hr,addLoads])
  exact ⟨upper,h,by omega⟩

end ResponsibilityOS.Integration

/-! ## Two selected observations, their withdrawal witnesses, and the actual handoff

Integer coordinates stand for arbitrary rational matrix and state entries with
independent positive denominators. Matrix entries additionally carry the scale
`scaleK`. All comparisons and every interval operation here are exact. -/
namespace ResponsibilityOS.Integration.LocalPulse
open BeaconEvidence FourPulseRecovery Handoff

structure Box where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- An interval [lo/q, hi/q] contains x/d (both scales must be positive). -/
abbrev Contains (b : Box) (q x d : Int) : Prop := b.lo*d ≤ x*q ∧ x*q ≤ b.hi*d

def add (a b : Box) : Box := ⟨a.lo+b.lo, a.hi+b.hi⟩

/-- Multiply a signed interval by a nonnegative interval. -/
def mulPositive (a b : Box) : Box :=
  ⟨min (a.lo*b.lo) (a.lo*b.hi), max (a.hi*b.lo) (a.hi*b.hi)⟩

private theorem weighted {lo hi a x p r t : Int} (hl : lo*t ≤ x)
    (hh : x ≤ hi*t) (ha : 0 ≤ a) (hp : p ≤ a) (hr : a ≤ r) (ht : 0 ≤ t) :
    min (lo*p) (lo*r)*t ≤ x*a ∧ x*a ≤ max (hi*p) (hi*r)*t := by
  have left : min (lo*p) (lo*r) ≤ lo*a := by
    by_cases h : 0 ≤ lo
    · exact Int.le_trans (Int.min_le_left ..) (Int.mul_le_mul_of_nonneg_left hp h)
    · exact Int.le_trans (Int.min_le_right ..) (Int.mul_le_mul_of_nonpos_left (by omega) hr)
  have right : hi*a ≤ max (hi*p) (hi*r) := by
    by_cases h : 0 ≤ hi
    · exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hr h) (Int.le_max_right ..)
    · exact Int.le_trans (Int.mul_le_mul_of_nonpos_left (by omega) hp) (Int.le_max_left ..)
  constructor
  · calc
      _ ≤ (lo*a)*t := Int.mul_le_mul_of_nonneg_right left ht
      _ = (lo*t)*a := by ac_rfl
      _ ≤ _ := Int.mul_le_mul_of_nonneg_right hl ha
  · calc
      _ ≤ (hi*t)*a := Int.mul_le_mul_of_nonneg_right hh ha
      _ = (hi*a)*t := by ac_rfl
      _ ≤ _ := Int.mul_le_mul_of_nonneg_right right ht

private theorem scaled_min (a b t : Int) (ht : 0 ≤ t) :
    min (a*t) (b*t) = min a b * t := by
  by_cases h : a ≤ b
  · simp only [Int.min_eq_left h, Int.min_eq_left (Int.mul_le_mul_of_nonneg_right h ht)]
  · have h' : b ≤ a := by omega
    simp only [Int.min_eq_right h', Int.min_eq_right (Int.mul_le_mul_of_nonneg_right h' ht)]

private theorem scaled_max (a b t : Int) (ht : 0 ≤ t) :
    max (a*t) (b*t) = max a b * t := by
  by_cases h : a ≤ b
  · simp only [Int.max_eq_right h, Int.max_eq_right (Int.mul_le_mul_of_nonneg_right h ht)]
  · have h' : b ≤ a := by omega
    simp only [Int.max_eq_left h', Int.max_eq_left (Int.mul_le_mul_of_nonneg_right h' ht)]

private theorem multiply_sound {b p : Box} {q h x d a s : Int}
    (hd : 0 ≤ d) (hs : 0 ≤ s) (ha : 0 ≤ a*h)
    (hx : Contains b q x d) (hm : Contains p h a s) :
    Contains (mulPositive b p) (q*h) (x*a) (d*s) := by
  have g := weighted hx.1 hx.2 ha hm.1 hm.2 hd
  simp only [← Int.mul_assoc b.lo, ← Int.mul_assoc b.hi, scaled_min _ _ _ hs,
    scaled_max _ _ _ hs] at g
  simpa only [Contains, mulPositive, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using g

abbrev I := FourPulseRecovery.Index
def rowIndices (i : I) : List I := [0,1,2,3].filter (· != i)
def entryBox (i j : I) : Box := ⟨(bounds i j).1, (bounds i j).2⟩
def noiseWidth : Int := 100000000000

/-- The unfolding is also used for arbitrary denominators in the soundness proof. -/
def offSum (A : I → I → Int) (x : I → Int) (i : I) : List I → Int
  | [] => 0
  | j :: js => A i j*x j + offSum A x i js

def offBox (x : I → Box) (i : I) : List I → Box
  | [] => ⟨0,0⟩
  | j :: js => add (mulPositive (x j) (entryBox i j)) (offBox x i js)

def fullRow (A : I → I → Int) (x : I → Int) (i : I) : Int :=
  A i i*x i + offSum A x i (rowIndices i)

-- This is exactly the row representation of the existing four-pulse model.
theorem same_observation (A : I → I → Int) (x : I → Int) (i : I) :
    fullRow A x i = observation A x i := by
  have cases' := (by decide : ∀ k : I, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) i
  rcases cases' with rfl | rfl | rfl | rfl <;> rfl

abbrev RowFits (A : I → I → Int) (s : Int) (x : I → Int) (d : Int) (i : I) : Prop :=
  (measurement i-noiseWidth)*(s*d) ≤ fullRow A x i ∧
  fullRow A x i ≤ (measurement i+noiseWidth)*(s*d)

abbrev FitsMatrix (A : I → I → Int) (s : Int) : Prop :=
  ∀ i j, Contains (entryBox i j) 1 (A i j) s

private theorem off_sound {A s x d q boxes} (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hm : FitsMatrix A s) (hx : ∀ j, Contains (boxes j) q (x j) d) (i : I) (js : List I) :
    Contains (offBox boxes i js) q (offSum A x i js) (d*s) := by
  induction js with
  | nil => simp [Contains, offBox, offSum]
  | cons j js ih =>
    have men := hm i j
    have nn : 0 ≤ A i j*1 := Int.le_trans
      (Int.mul_nonneg (Int.ofNat_zero_le _) hs) men.1
    have a := multiply_sound hd hs nn (hx j) men
    simp only [Int.mul_one] at a
    constructor
    · simpa [Contains, offBox, offSum, add, Int.add_mul, Int.mul_add, Int.mul_comm] using Int.add_le_add a.1 ih.1
    · simpa [Contains, offBox, offSum, add, Int.add_mul, Int.mul_add, Int.mul_comm] using Int.add_le_add a.2 ih.2

/-- Row contractor for a box at common scale q; residual / diagonal is an
interval product by the reciprocal [1/diagHi, 1/diagLo]. -/
def contractAt (i : I) (reading q : Int) (boxes : I → Box) : Box :=
  let off := offBox boxes i (rowIndices i)
  let residual : Box := ⟨(reading-noiseWidth)*q-off.hi,
                          (reading+noiseWidth)*q-off.lo⟩
  mulPositive residual (entryBox i i)

def contract (i : I) := contractAt i (measurement i)

def diagScale (i : I) : Int := (entryBox i i).lo*(entryBox i i).hi

private theorem divide_positive {res t : Box} {a x q d s : Int} (hs : 0 < s) (hd : 0 < d)
    (dt : 0 < t.lo ∧ 0 < t.hi) (diag : t.lo*s ≤ a ∧ a ≤ t.hi*s)
    (b : Contains res q (a*x) (d*s)) :
    Contains (mulPositive res t) (q*(t.lo*t.hi)) x d := by
  have ap : 0 < a := Int.lt_of_lt_of_le (Int.mul_pos dt.1 hs) diag.1
  have inv : Contains t (t.lo*t.hi) s a := by
    constructor
    · simpa [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using
        Int.mul_le_mul_of_nonneg_left diag.2 (Int.le_of_lt dt.1)
    · simpa [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using
        Int.mul_le_mul_of_nonneg_left diag.1 (Int.le_of_lt dt.2)
  have sc : 0 < s*(t.lo*t.hi) := Int.mul_pos hs (Int.mul_pos dt.1 dt.2)
  have fin := multiply_sound (Int.mul_nonneg (Int.le_of_lt hd) (Int.le_of_lt hs))
    (Int.le_of_lt ap) (Int.le_of_lt sc) b inv
  have cancel := Int.mul_pos hs ap
  constructor
  · apply Int.le_of_mul_le_mul_right _ cancel
    simpa only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using fin.1
  · apply Int.le_of_mul_le_mul_right _ cancel
    simpa only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using fin.2

theorem contract_sound {A s x d q boxes} (hs : 0 < s) (hd : 0 < d) (hq : 0 < q)
    (hm : FitsMatrix A s) (hx : ∀ j, Contains (boxes j) q (x j) d)
    (i : I) (hn : RowFits A s x d i) :
    Contains (contract i q boxes) (q*diagScale i) (x i) d := by
  let t := entryBox i i
  have dt : 0 < t.lo ∧ 0 < t.hi :=
    (by decide : ∀ j : I, 0 < (entryBox j j).lo ∧ 0 < (entryBox j j).hi) i
  have diag : t.lo*s ≤ A i i ∧ A i i ≤ t.hi*s := by
    simpa [Contains,t] using hm i i
  let off := offBox boxes i (rowIndices i)
  let mix := offSum A x i (rowIndices i)
  have bounds' : Contains off q mix (d*s) :=
    off_sound (Int.le_of_lt hs) (Int.le_of_lt hd) hm hx _ _
  have l := Int.mul_le_mul_of_nonneg_right hn.1 (Int.le_of_lt hq)
  have u := Int.mul_le_mul_of_nonneg_right hn.2 (Int.le_of_lt hq)
  change _ ≤ (A i i*x i + mix)*q at l
  change (A i i*x i + mix)*q ≤ _ at u
  let residual : Box := ⟨(measurement i-noiseWidth)*q-off.hi, (measurement i+noiseWidth)*q-off.lo⟩
  have b : Contains residual q (A i i*x i) (d*s) := by
    obtain ⟨low,high⟩ := bounds'
    change ((measurement i-noiseWidth)*q-off.hi)*(d*s) ≤ _ ∧
      _ ≤ ((measurement i+noiseWidth)*q-off.lo)*(d*s)
    simp only [Int.add_mul, Int.sub_mul] at l u ⊢
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at l u low high ⊢
    omega
  exact divide_positive hs hd dt diag b

/-- A single local report 1/10, noise 1/1000, and independent |x| ≤ 2
suffice for the 4/5 policy on any finite row satisfying the Beacon row-sum
bound. The list contains every off-diagonal term, including signed states. -/
def uniformResidual : Box :=
  ⟨256*(measurement 0-noiseWidth)-2*(scaleK:Int),
   256*(measurement 0+noiseWidth)+2*(scaleK:Int)⟩

def uniformInterval := mulPositive uniformResidual (entryBox 0 0)

theorem arbitrary_row_interval {a x : Int} {s d : Nat} (terms : List (Int × Int))
    (hs : 0 < s) (hd : 0 < d)
    (diag : (entryBox 0 0).lo*(s:Int) ≤ a ∧ a ≤ (entryBox 0 0).hi*(s:Int))
    (state : ∀ t ∈ terms, t.2.natAbs ≤ 2*d)
    (weight : 256*mixedWeight terms ≤ scaleK*s)
    (report : (measurement 0-noiseWidth)*((s:Int)*d) ≤ a*x+mixedSum terms ∧
      a*x+mixedSum terms ≤ (measurement 0+noiseWidth)*((s:Int)*d)) :
    Contains uniformInterval (256*diagScale 0) x d := by
  have sum := mixedSum_bound terms (2*d) state
  have left := Nat.mul_le_mul_left 256 sum
  have right := Nat.mul_le_mul_right (2*d) weight
  rw [← Nat.mul_assoc] at left
  have ab := Int.ofNat_le.mpr (Nat.le_trans left right)
  simp only [Int.ofNat_mul] at ab
  change 256*((mixedSum terms).natAbs:Int) ≤ (100000000000000*(s:Int))*(2*(d:Int)) at ab
  have rearrange : (100000000000000*(s:Int))*(2*(d:Int)) =
      (100000000000000*2)*((s:Int)*d) := by ac_rfl
  rw [rearrange] at ab
  have mag := Int.natAbs_eq (mixedSum terms)
  have npos : (0:Int) < s := by omega
  have dpos : (0:Int) < d := by omega
  apply divide_positive npos dpos (by decide) diag
  obtain ⟨low,high⟩ := report
  change 9900000000000*((s:Int)*d) ≤ a*x+mixedSum terms at low
  change a*x+mixedSum terms ≤ 10100000000000*((s:Int)*d) at high
  change 2334400000000000*((d:Int)*s) ≤ (a*x)*256 ∧ (a*x)*256 ≤ 2785600000000000*((d:Int)*s)
  rw [Int.mul_comm (d:Int) (s:Int), Int.mul_comm (a*x) 256]
  omega

theorem arbitrary_row_review :
    classify (5*uniformInterval.lo) (5*uniformInterval.hi) (4*(256*diagScale 0)) =
      .nonApplicable := by decide

def priorBox : Box := ⟨-2,2⟩
abbrev prior (w : I → Int) (d : Int) : Prop := ∀ j, Contains priorBox 1 (w j) d
def oneBox (i : I) : Box := contract i 1 (fun _ => priorBox)
def firstScale : Int := diagScale 0
def firstSweep (i : I) : Box :=
  if i = 0 ∨ i = 1 then oneBox i else ⟨-2*firstScale,2*firstScale⟩
def twoBox := contract 0 firstScale firstSweep
def twoScale := firstScale*diagScale 0

/-- All scaled computations below compare by cross multiplication. The contractor
outputs for these rows already lie in the old boxes, so intersection is redundant. -/
theorem computed_endpoints :
    (oneBox 0).lo*10957793599146 = 4947211863113*firstScale ∧
    (oneBox 0).hi*8196030617802 = 5052788136887*firstScale ∧
    (oneBox 1).lo*5478896799573 = 4972698487073*firstScale ∧
    (oneBox 1).hi*4098015308901 = 5027301512927*firstScale ∧
    twoBox.lo*89810411842155391519597092 = 40553979726753585460861001*twoScale ∧
    twoBox.hi*7484200986846282626633091 = 4611280788402043350270089*twoScale ∧
    451550*twoScale ≤ 1000000*twoBox.lo ∧ 1000000*twoBox.hi ≤ 616136*twoScale ∧
    10000*twoBox.hi < 6163*twoScale ∧ 6163*firstScale < 10000*(oneBox 0).hi := by decide

theorem one_review :
    let check := fun b => classify (1000*(oneBox 0).lo) (1000*(oneBox 0).hi) (b*firstScale)
    check 800 = .nonApplicable ∧ check 600 = .hold ∧ check 250 = .required := by decide

theorem two_row_sound {A s x d} (hs : 0 < s) (hd : 0 < d) (hm : FitsMatrix A s)
    (hx : prior x d) (row0 : RowFits A s x d 0) (row1 : RowFits A s x d 1) :
    Contains twoBox twoScale (x 0) d := by
  have positive : 0 < firstScale := by decide
  apply contract_sound hs hd positive hm _ 0 row0
  intro i
  unfold firstSweep
  split
  next h =>
    rcases h with rfl | rfl
    · simpa [firstScale,oneBox] using contract_sound hs hd (by decide : (0:Int) < 1) hm hx 0 row0
    · simpa [firstScale,oneBox,show diagScale 1 = diagScale 0 by decide] using
        contract_sound hs hd (by decide : (0:Int) < 1) hm hx 1 row1
  next _ =>
    obtain ⟨l,r⟩ := hx i
    constructor
    · simpa [priorBox,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using
        Int.mul_le_mul_of_nonneg_right l (Int.le_of_lt positive)
    · simpa [priorBox,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using
        Int.mul_le_mul_of_nonneg_right r (Int.le_of_lt positive)

structure World where
  matrix : I → I → Int
  s : Int
  state : I → Int
  d : Int

abbrev Admissible (w : World) := 0 < w.s ∧ 0 < w.d ∧ FitsMatrix w.matrix w.s
abbrev Seen (w : World) (i : I) := RowFits w.matrix w.s w.state w.d i
abbrev Bounded (w : World) := prior w.state w.d
abbrev High (w : World) := 6163*w.d < 10000*w.state 0
abbrev WithinKey (w : World) := w.state 0 ≤ w.d

def endpointMatrix (i j : I) : Int :=
  if i = j then (entryBox i j).lo else (entryBox i j).hi

/-- Both histories in a singleton collision use exactly the same matrix and
reported observation. The sign selects the side of the diagnostic threshold. -/
def singletonWitness (i : I) (upper : Bool) : World :=
  let a := endpointMatrix 0 0
  let z : Int := if upper then 1 else 0
  let x := if i = 0 then
    fun j => if j = 0 then measurement 0 + (if upper then noiseWidth else -noiseWidth) +
                          2 * offSum endpointMatrix (fun _ => 1) 0 (rowIndices 0)
             else -2*a
    else fun j => if j = 0 then z*a else if j = i then measurement i-endpointMatrix i 0*z else 0
  ⟨endpointMatrix,1,x,a⟩

theorem singleton_collisions (i : I) :
    let l := singletonWitness i false
    let h := singletonWitness i true
    Admissible l ∧ Admissible h ∧ Seen l i ∧ Seen h i ∧ Bounded l ∧ Bounded h ∧
    ¬High l ∧ High h ∧ WithinKey l ∧ WithinKey h := by
  revert i
  decide

/-- Use the exact-decoder criterion on the fiber of the actual fixed report.
Every singleton, and therefore every strict subset of a singleton, fails here. -/
theorem singleton_no_decoder (i : I) :
    let reports := fun (_ _ : Unit) (w : World) (_ : Unit) => Admissible w ∧ Bounded w ∧ Seen w i
    let answer := fun (_ : Unit) (w : World) => decide (High w)
    ¬ ∃ decode : Unit → Unit → Unit → Option Bool,
        (∀ c t w r, reports c t w r → decode c t r = some (answer c w)) ∧
        (∀ c t r, (¬ ∃ w, reports c t w r) → decode c t r = none) := by
  dsimp only
  intro existsDecoder
  have h := (EvidenceDecoding.exactDecoder_iff _ _).mp existsDecoder
  obtain ⟨al,ah,sl,sh,bl,bh,notHigh,high,_⟩ := singleton_collisions i
  have clash := h () () _ _ () ⟨al,bl,sl⟩ ⟨ah,bh,sh⟩
  simp [notHigh,high] at clash

/-- Cramer's numerators for the all-row midpoint witness. Correctness of this
particular solve is checked directly against all four original observations. -/
private def det3 (a b c d e f g h k : Int) :=
  a*(e*k-f*h)-b*(d*k-f*g)+c*(d*h-e*g)

private def det4 (a : I → I → Int) : Int :=
  let minor := fun j k l => det3 (a 1 j) (a 1 k) (a 1 l) (a 2 j) (a 2 k) (a 2 l)
                                 (a 3 j) (a 3 k) (a 3 l)
  a 0 0*minor 1 2 3-a 0 1*minor 0 2 3+a 0 2*minor 0 1 3-a 0 3*minor 0 1 2

def midpointWitness : World :=
  let m := fun i j => (entryBox i j).lo+(entryBox i j).hi
  let x := fun j => det4 (fun i k => if k = j then 2*measurement i else m i k)
  ⟨m,2,x,det4 m⟩

theorem midpoint_is_live : Admissible midpointWitness ∧ Bounded midpointWitness ∧
    (∀ i, fullRow midpointWitness.matrix midpointWitness.state i =
          measurement i*(midpointWitness.s*midpointWitness.d)) ∧
    (∀ i, Seen midpointWitness i) ∧ ¬High midpointWitness ∧ WithinKey midpointWitness := by decide

/-- Omitting the independent state bound admits an exact two-row solution with
x₀=1. The other two unconstrained coordinates are determined by a 2×2 solve. -/
def unboundedWitness : World :=
  let a := endpointMatrix 0 0
  let b := endpointMatrix 0 1
  let c := endpointMatrix 0 2
  let t := measurement 0-a
  let u := measurement 1-b
  let d := c*a-b*b
  ⟨endpointMatrix,1,(fun i => match i with
    | 0 => d | 1 => c*u-b*t | 2 => a*t-b*u | 3 => 0),d⟩

structure Withdrawal where
  row0 : Bool
  row1 : Bool
  stateBound : Bool
  deriving DecidableEq, Repr

def Withdrawal.any (m : Withdrawal) : Bool := m.row0 || m.row1 || m.stateBound
abbrev Live (m : Withdrawal) (w : World) :=
  Admissible w ∧ (m.row0 = false → Seen w 0) ∧ (m.row1 = false → Seen w 1) ∧
    (m.stateBound = false → Bounded w)

def restored (m : Withdrawal) : World :=
  if m.row0 then singletonWitness 1 true else if m.row1 then singletonWitness 0 true
  else unboundedWitness

theorem restored_high (m : Withdrawal) (removed : m.any = true) :
    Live m (restored m) ∧ High (restored m) ∧ WithinKey (restored m) := by
  rcases m with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> first | contradiction | decide

theorem low_remains (m : Withdrawal) : Live m midpointWitness ∧ ¬High midpointWitness ∧
    WithinKey midpointWitness := by
  obtain ⟨a,b,_,r,lo,cap⟩ := midpoint_is_live
  exact ⟨⟨a,fun _ => r 0,fun _ => r 1,fun _ => b⟩,lo,cap⟩

private theorem clear_high {w : World} (hd : 0 < w.d)
    (h : Contains twoBox twoScale (w.state 0) w.d) : ¬High w := by
  have e : 10000*twoBox.hi ≤ 6163*twoScale := by decide
  have big := Int.mul_le_mul_of_nonneg_left h.2 (by decide : (0:Int) ≤ 10000)
  have endpoint := Int.mul_le_mul_of_nonneg_right e (Int.le_of_lt hd)
  have compare : (10000*w.state 0)*twoScale ≤ (6163*w.d)*twoScale := by
    calc
      _ = 10000*(w.state 0*twoScale) := Int.mul_assoc ..
      _ ≤ 10000*(twoBox.hi*w.d) := big
      _ = (10000*twoBox.hi)*w.d := (Int.mul_assoc ..).symm
      _ ≤ (6163*twoScale)*w.d := endpoint
      _ = _ := by ac_rfl
  have := Int.le_of_mul_le_mul_right compare (by decide : 0 < twoScale)
  unfold High
  omega

/-- Exact reachability of a high key under all eight withdrawal masks, including
the empty mask, in the declared rational interval base model. -/
theorem high_iff_withdrawn (m : Withdrawal) :
    (∃ w : World, Live m w ∧ High w ∧ WithinKey w) ↔ m.any = true := by
  constructor
  · rintro ⟨w,⟨⟨hs,hd,hm⟩,r0,r1,prior'⟩,high,_⟩
    cases h : m.any with
    | true => rfl
    | false =>
      have allLive : m.row0 = false ∧ m.row1 = false ∧ m.stateBound = false := by
        simpa [Withdrawal.any,Bool.or_eq_false_iff,and_assoc] using h
      exact False.elim (clear_high hd (two_row_sound hs hd hm
        (prior' allLive.2.2) (r0 allLive.1) (r1 allLive.2.1)) high)
  · exact fun h => ⟨restored m,restored_high m h⟩

/-- A fixed subset suffices at these readings if every two admissible histories
with the shared prior and those readings agree on the strict-threshold answer. -/
abbrev Decisive (rows : List I) :=
  ∀ a b : World, Admissible a → Bounded a → (∀ i ∈ rows, Seen a i) →
    Admissible b → Bounded b → (∀ i ∈ rows, Seen b i) → (High a ↔ High b)

theorem minimum_two : Decisive [0,1] ∧ ∀ rows, Decisive rows → 2 ≤ rows.length := by
  constructor
  · intro a b ha ba seenA hb bb seenB
    have na := clear_high ha.2.1 (two_row_sound ha.1 ha.2.1 ha.2.2 ba
      (seenA 0 (by decide)) (seenA 1 (by decide)))
    have nb := clear_high hb.2.1 (two_row_sound hb.1 hb.2.1 hb.2.2 bb
      (seenB 0 (by decide)) (seenB 1 (by decide)))
    exact ⟨fun h => False.elim (na h), fun h => False.elim (nb h)⟩
  · intro rows decisive
    have contradictionAt (i : I) (sub : ∀ k ∈ rows, k = i) : False := by
      obtain ⟨al,ah,sl,sh,bl,bh,notHigh,high,_⟩ := singleton_collisions i
      have flip := decisive _ _ al bl (fun k hk => (sub k hk) ▸ sl)
        ah bh (fun k hk => (sub k hk) ▸ sh)
      exact notHigh (flip.mpr high)
    cases rows with
    | nil => exact False.elim (contradictionAt 0 (by simp))
    | cons i tail =>
      cases tail with
      | nil => exact False.elim (contradictionAt i (by simp))
      | cons k rest => simp

inductive Dependency where
  | observation0 | observation1 | independentStateBound
  deriving DecidableEq, Repr

/-- Independently resolved model, rule and evidence IDs for this finite protocol.
The labels and calibrated numeric matrix table must both match the receiver's
declared reference. Authenticity of that source is external to this model. -/
structure Binding where
  subject : String := "four-pulse/0"
  action : String := "additional-review"
  ruleVersion : String := "x0>6163/10000-v1"
  generation : Nat := 0
  matrixModel : String := "beacon-128-interval-v1"
  matrixEntries : List (Nat × Nat) := kernelTable
  noiseModel : String := "independent-absolute-1/1000-v1"
  correlationModel : String := "entry-box-v1"
  calibration : String := "four-pulse-cal-v1"
  units : String := "pulse-coefficient"
  row0Source : String := "O0"
  row1Source : String := "O1"
  boundSource : String := "independent-Xbound-2-v1"
  validFrom : Nat := 0
  validThrough : Nat := 0
  deriving DecidableEq, Repr

def referenceAt (epoch : Nat) : Binding :=
  {generation := epoch, validFrom := epoch, validThrough := epoch}

/-- Two numerator readings in the declared 10⁻¹⁴ units and the state bound in
coefficient units. Options distinguish a withdrawn input from a zero reading. -/
structure Acquisition where
  y0 : Option Int
  y1 : Option Int
  bound : Option Nat
  deriving DecidableEq, Repr

def remaining (m : Withdrawal) : Acquisition :=
  ⟨if m.row0 then none else some (measurement 0),
   if m.row1 then none else some (measurement 1),
   if m.stateBound then none else some 2⟩

def measured : Acquisition := remaining ⟨false,false,false⟩

/-- Recompute from the supplied numbers: first update both measured rows from
the prior, then update row 0 using the previous row-1 enclosure. -/
def replay (y0 y1 : Int) (cap : Nat) : Box :=
  let prior' : Box := ⟨-(cap:Int),cap⟩
  let first := fun i =>
    if i = 0 then contractAt 0 y0 1 (fun _ => prior')
    else if i = 1 then contractAt 1 y1 1 (fun _ => prior')
    else ⟨-(cap:Int)*firstScale,(cap:Int)*firstScale⟩
  contractAt 0 y0 firstScale first

theorem replay_reference : replay (measurement 0) (measurement 1) 2 = twoBox := by decide

structure Packet where
  binding : Binding
  readings : Acquisition
  dependencies : List Dependency
  endpoints : Box
  denominator : Int
  deriving DecidableEq, Repr

def issue (ctx : Binding) (raw : Acquisition) : Option Packet := do
  let y0 ← raw.y0
  let y1 ← raw.y1
  let cap ← raw.bound
  return ⟨ctx,raw,[.observation0,.observation1,.independentStateBound],
    replay y0 y1 cap,twoScale⟩

/-- Live certificate verification is restricted to the proved diagnostic report
and model. Independent acquisition, policy, calibration, and epoch are mandatory;
even a freshly regenerated packet is rejected outside this reference fiber. -/
def verify (expected : Binding) (now : Nat) (raw : Acquisition) (p : Packet) : Bool :=
  decide (expected = referenceAt now ∧ raw = measured ∧ issue expected raw = some p)

private theorem replayed_packet {expected now raw p} (ok : verify expected now raw p = true) :
    p.endpoints = twoBox ∧ p.denominator = twoScale := by
  obtain ⟨_,rfl,replayed⟩ := of_decide_eq_true ok
  change some _ = some p at replayed
  cases Option.some.inj replayed
  exact ⟨replay_reference,rfl⟩

theorem verified_endpoints {expected now raw p} (ok : verify expected now raw p = true)
    {w : World} (live : Live ⟨false,false,false⟩ w) :
    Contains p.endpoints p.denominator (w.state 0) w.d := by
  obtain ⟨ends,den⟩ := replayed_packet ok
  rw [ends,den]
  exact two_row_sound live.1.1 live.1.2.1 live.1.2.2 (live.2.2.2 rfl)
    (live.2.1 rfl) (live.2.2.1 rfl)

/-- For the reference case the live packet justifies omitting the conditional
review. In a fresh withdrawal generation we recompute high/low reachability
from the surviving constraints. This branch takes no historical endpoint. -/
def currentReview (ctx : Binding) (epoch : Nat) (raw : Acquisition) (packet : Option Packet)
    (m : Withdrawal) : Option Review :=
  if m.any then
    if ctx = referenceAt epoch ∧ 0 < epoch ∧ raw = remaining m then some .hold else none
  else do
    let p ← packet
    if verify ctx epoch raw p then
      return classify (10000*p.endpoints.lo) (10000*p.endpoints.hi) (6163*p.denominator)
    else none

private theorem review_value {ctx epoch raw packet m v}
    (ok : currentReview ctx epoch raw packet m = some v) :
    v = (if m.any then .hold else .nonApplicable) := by
  unfold currentReview at ok
  split at ok <;> rename_i h
  · split at ok <;> simp_all
  · cases packet with
    | none => cases ok
    | some p =>
      simp only [Option.bind_some,bind,pure,Pure.pure] at ok
      cases hv : verify ctx epoch raw p with
      | false => simp [hv] at ok
      | true =>
        have ⟨ends,den⟩ := replayed_packet hv
        have verdict : classify (10000*twoBox.lo) (10000*twoBox.hi) (6163*twoScale) =
            .nonApplicable := by decide
        simp_all

theorem dispatch_reaches_high {ctx epoch raw packet m v}
    (ok : currentReview ctx epoch raw packet m = some v) :
    (∃ w, Live m w ∧ High w ∧ WithinKey w) ↔ v ≠ .nonApplicable := by
  rw [high_iff_withdrawn,review_value ok]
  cases m.any <;> decide

private def activeClasses (review : Review) : List Bool :=
  if review = .nonApplicable then Example.beforeWithdrawal else Example.afterWithdrawal

/-- The compressed key appears once under several withdrawals. Its high-case
witness satisfies exactly the remaining constraints in the current generation. -/
theorem shared_key_semantics {ctx epoch raw packet m v}
    (ok : currentReview ctx epoch raw packet m = some v) (k : Example.Key) (hk : k = 0 ∨ k = 1) :
    (Example.leftLoad k ∈ (activeClasses v).flatMap (Example.leftRows k)) ↔
      ∃ w, Live m w ∧ High w ∧ WithinKey w := by
  rw [dispatch_reaches_high ok]
  rcases hk with rfl | rfl <;> cases v <;> decide

def handoff (ctx : Binding) (epoch : Nat) (raw : Acquisition) (packet : Option Packet)
    (m : Withdrawal) (profile : Example.Profile) (gates : Stages Bool) : Option (Stages (Option Bool)) :=
  (currentReview ctx epoch raw packet m).map fun review =>
    certificateStages 3 (certificateUpper (summarize Example.leftRows)
      (summarize (Example.rightRows profile)) Example.keys (activeClasses review)) gates

theorem handoff_matches_raw {ctx epoch raw packet m v} (ok : currentReview ctx epoch raw packet m = some v)
    (profile : Example.Profile) (gates : Stages Bool) :
    handoff ctx epoch raw packet m profile gates =
      some (rawStages 3 (rawTotals Example.leftRows (Example.rightRows profile)
        Example.keys (activeClasses v)) gates) := by
  simp [handoff,ok,staged_verdict_exact]

theorem returned_profiles {ctx epoch raw packet m v} (ok : currentReview ctx epoch raw packet m = some v) :
    let upper := fun prof => certificateUpper (summarize Example.leftRows)
      (summarize (Example.rightRows prof)) Example.keys (activeClasses v)
    upper 3 = some (if m.any then 4 else 2) ∧ upper 1 = some 2 := by
  rw [review_value ok]
  cases m.any <;> decide

theorem handoff_retains_resource_gate (ctx : Binding) (now : Nat) (raw : Acquisition)
    (p : Option Packet) (m : Withdrawal) (profile : Example.Profile)
    (a auth ex eff duty : Bool) (b : Lineage.Boundary)
    (epoch : b.epochChanged = true) (linked : b.linkedResource = true)
    (scope : b.scopeChanged = true) (check : b.resourceStatus ≠ .pass) :
    ((handoff ctx now raw p m profile (policyGates a auth ex eff duty b.resourceReady)).bind
      Stages.closure) ≠ some true := by
  unfold handoff
  cases currentReview ctx now raw p m with
  | none => simp
  | some v => exact resource_block_survives_handoff _ _ _ _ _ _ _ b epoch linked scope check

/-- All masks actually reach the advertised current classification. In the
withdrawal branch, newly authenticated remaining observations suffice, even
when the historical packet is absent; the original packet cannot certify a
new generation's live review. -/
theorem reachable_reviews (m : Withdrawal) :
    let now := if m.any then 1 else 0
    let packet := if m.any then none else issue (referenceAt 0) measured
    currentReview (referenceAt now) now (remaining m) packet m =
      some (if m.any then .hold else .nonApplicable) := by
  rcases m with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem replay_scope_rejections :
    let live : Withdrawal := ⟨false,false,false⟩
    let lost : Withdrawal := ⟨false,true,false⟩
    let ctx := referenceAt 0
    let old := issue ctx measured
    let alt := { measured with y0 := some (measurement 0+1) }
    let changed := { ctx with correlationModel := "common-error" }
    currentReview ctx 0 alt (issue ctx alt) live = none ∧
    currentReview ctx 0 measured (issue ctx alt) live = none ∧
    currentReview changed 0 measured (issue changed measured) live = none ∧
    currentReview ctx 1 measured old live = none ∧
    currentReview (referenceAt 1) 1 measured old live = none ∧
    currentReview ctx 1 (remaining lost) old lost = none ∧
    currentReview (referenceAt 1) 1 alt none lost = none := by decide

end ResponsibilityOS.Integration.LocalPulse
