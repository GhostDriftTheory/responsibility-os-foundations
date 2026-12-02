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

end ResponsibilityOS.Integration
