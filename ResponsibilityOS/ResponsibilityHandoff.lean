import Std

/-!
# Exact handoff after evidence withdrawal (report §5)

An integer load denotes a count of fixed-size units. One unit in the worked
example is 1/4. A common denominator therefore also accommodates any finite
collection of rational loads. `none` means no compatible case. Within one key,
all active left/right pairs are assumed jointly possible. Active withdrawal
classes are supplied by the recipient for the withdrawal it actually knows.
-/

namespace ResponsibilityOS.Handoff

/-- Maximum on optional loads, with an empty group represented by `none`. -/
def heavier : Option Int → Option Int → Option Int
  | none, b => b
  | a, none => a
  | some a, some b => some (if a ≤ b then b else a)

/-- A pair exists exactly when both of its components exist. -/
def addLoads : Option Int → Option Int → Option Int
  | some a, some b => some (a + b)
  | _, _ => none

def maximum : List Int → Option Int
  | [] => none
  | a :: rest => heavier (some a) (maximum rest)

private theorem heavier_assoc (a b c : Option Int) :
    heavier (heavier a b) c = heavier a (heavier b c) := by
  cases a <;> cases b <;> cases c <;> simp [heavier] <;>
    (repeat' split) <;> omega

private theorem add_right_distrib (a b c : Option Int) :
    addLoads a (heavier b c) = heavier (addLoads a b) (addLoads a c) := by
  cases a <;> cases b <;> cases c <;> simp [heavier, addLoads] <;>
    (repeat' split) <;> omega

private theorem add_left_distrib (a b c : Option Int) :
    addLoads (heavier a b) c = heavier (addLoads a c) (addLoads b c) := by
  cases a <;> cases b <;> cases c <;> simp [heavier, addLoads] <;>
    (repeat' split) <;> omega

theorem maximum_append (xs ys : List Int) :
    maximum (xs ++ ys) = heavier (maximum xs) (maximum ys) := by
  induction xs with
  | nil => simp only [List.nil_append, maximum]; cases maximum ys <;> rfl
  | cons x xs ih => simp only [List.cons_append, maximum, ih, heavier_assoc]

private theorem maximum_shift (a : Int) (ys : List Int) :
    maximum (ys.map (fun y => a + y)) = addLoads (some a) (maximum ys) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, maximum, ih, add_right_distrib]
    rfl

/-- Enumerate all compatible pairs at one shared key, without compression. -/
def pairLoads (xs ys : List Int) : List Int :=
  xs.flatMap (fun x => ys.map (fun y => x + y))

theorem maximum_pairs (xs ys : List Int) :
    maximum (pairLoads xs ys) = addLoads (maximum xs) (maximum ys) := by
  induction xs with
  | nil => cases maximum ys <;> rfl
  | cons x xs ih =>
    change maximum (ys.map (fun y => x + y) ++ pairLoads xs ys) = _
    rw [maximum_append, maximum_shift, ih]
    exact (add_left_distrib (some x) (maximum xs) (maximum ys)).symm

/-- Read the maxima of the requested groups from a transmitted certificate. -/
def groupMaximum {ι : Type} (lookup : ι → Option Int) : List ι → Option Int
  | [] => none
  | i :: rest => heavier (lookup i) (groupMaximum lookup rest)

private theorem maximum_groups {ι : Type} (rows : ι → List Int) (indices : List ι) :
    maximum (indices.flatMap rows) = groupMaximum (fun i => maximum (rows i)) indices := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    change maximum (rows i ++ rest.flatMap rows) = _
    rw [maximum_append, ih]
    rfl

/-- A bucket contains the loads of all rows with this exact (key, withdrawal class). -/
abbrev Buckets (Key Mask : Type) := Key → Mask → List Int
abbrev Certificate (Key Mask : Type) := Key → Mask → Option Int

def summarize {K M : Type} (rows : Buckets K M) : Certificate K M :=
  fun key mask => maximum (rows key mask)

/-- The intermediate list of active classes can be computed from any known
withdrawal set, for example by filtering for required-evidence subsets. -/
def rawTotals {K M : Type} (left right : Buckets K M)
    (selected : List K) (active : List M) : List Int :=
  selected.flatMap fun k =>
    pairLoads (active.flatMap (left k)) (active.flatMap (right k))

def certificateUpper {K M : Type} (left right : Certificate K M)
    (selected : List K) (active : List M) : Option Int :=
  groupMaximum (fun k => addLoads (groupMaximum (left k) active)
                                  (groupMaximum (right k) active)) selected

/-- Exact max-plus reconstruction for all finite selections, including empty
selections and missing matches. Local witnesses attaining both maxima can be paired
because the reference semantics takes the full product within a shared key. -/
theorem handoff_exact {K M : Type} (left right : Buckets K M)
    (selected : List K) (active : List M) :
    maximum (rawTotals left right selected active) =
      certificateUpper (summarize left) (summarize right) selected active := by
  unfold rawTotals certificateUpper summarize
  rw [maximum_groups]
  simp only [maximum_pairs, maximum_groups]

theorem maximum_none_iff (xs : List Int) : maximum xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [maximum]
  | cons x xs => cases h : maximum xs <;> simp [maximum, h, heavier]

/-- A returned upper bound passes the threshold only if a case exists.
`some false` is a failure to establish uniform compliance. -/
def upperVerdict (limit : Int) (upper : Option Int) : Option Bool :=
  upper.map (fun u => decide (u ≤ limit))

/-- An independent threshold check over every uncompressed pair. -/
def rawVerdict (limit : Int) (xs : List Int) : Option Bool :=
  match xs with
  | [] => none
  | _ :: _ => some (xs.all (fun x => decide (x ≤ limit)))

private theorem maximum_le_iff (limit : Int) (xs : List Int) :
    (maximum xs).getD limit ≤ limit ↔ ∀ x ∈ xs, x ≤ limit := by
  induction xs with
  | nil => simp [maximum]
  | cons x xs ih =>
    cases h : maximum xs with
    | none =>
      have e := (maximum_none_iff xs).mp h
      subst xs
      simp [maximum, heavier]
    | some v =>
      simp only [h, Option.getD_some] at ih
      simp only [maximum, h, heavier, Option.getD_some, List.forall_mem_cons]
      rw [← ih]
      split <;> omega

theorem threshold_exact (limit : Int) (xs : List Int) :
    upperVerdict limit (maximum xs) = rawVerdict limit xs := by
  cases h : maximum xs with
  | none =>
    have e := (maximum_none_iff xs).mp h
    subst xs
    rfl
  | some v =>
    have hi := maximum_le_iff limit xs
    simp only [h, Option.getD_some] at hi
    cases xs with
    | nil => simp [maximum] at h
    | cons a rest =>
      change some (decide (v ≤ limit)) = some ((a :: rest).all fun x => decide (x ≤ limit))
      apply congrArg some
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq, List.all_eq_true] using hi

theorem certified_verdict_exact {K M : Type} (left right : Buckets K M)
    (selected : List K) (active : List M) (limit : Int) :
    upperVerdict limit (certificateUpper (summarize left) (summarize right) selected active) =
      rawVerdict limit (rawTotals left right selected active) := by
  rw [← handoff_exact, threshold_exact]

/-- Recipient evidence is common to all cases of the same subject, action and
time. The three flags correspond to the cumulative *non-numeric* requirements
in the Python evaluator. Resource readiness is supplied by the boundary rule. -/
structure Stages (α : Type) where
  adoption : α
  eligibility : α
  closure : α
  deriving DecidableEq, Repr

def policyGates (attributed authorized executed effect openDuty resourceReady : Bool) :
    Stages Bool :=
  let eligible := attributed && authorized
  ⟨attributed, eligible, eligible && executed && effect && !openDuty && resourceReady⟩

/-- Check the selected stage separately on every compatible raw case. -/
def rawStage (limit : Int) (gate : Bool) (xs : List Int) : Option Bool :=
  match xs with
  | [] => none
  | _ :: _ => some (xs.all fun x => decide (x ≤ limit) && gate)

private theorem gate_raw (limit : Int) (gate : Bool) (xs : List Int) :
    (rawVerdict limit xs).map (fun b => b && gate) = rawStage limit gate xs := by
  cases xs with
  | nil => rfl
  | cons x xs => cases gate <;> simp [rawVerdict, rawStage, List.all_cons]

def certificateStages (limit : Int) (upper : Option Int) (gates : Stages Bool) :
    Stages (Option Bool) :=
  let verdict := upperVerdict limit upper
  ⟨verdict.map (· && gates.adoption), verdict.map (· && gates.eligibility),
   verdict.map (· && gates.closure)⟩

def rawStages (limit : Int) (xs : List Int) (gates : Stages Bool) : Stages (Option Bool) :=
  ⟨rawStage limit gates.adoption xs, rawStage limit gates.eligibility xs,
   rawStage limit gates.closure xs⟩

/-- All three stages agree with universal evaluation over raw cases, even
when there is no case and when a non-numeric condition forces a hold. -/
theorem staged_verdict_exact {K M : Type} (left right : Buckets K M)
    (selected : List K) (active : List M) (limit : Int) (gates : Stages Bool) :
    certificateStages limit (certificateUpper (summarize left) (summarize right) selected active) gates =
      rawStages limit (rawTotals left right selected active) gates := by
  simp only [certificateStages, rawStages, certified_verdict_exact, gate_raw]

/-! ## Separating example and single-key responses (§§5.1–5.2) -/

namespace Example

abbrev Key := Fin 4
abbrev Profile := Fin 6

/-- The six ways for exactly two of the four keys to carry two units. -/
def isHigh (p : Profile) (k : Key) : Bool :=
  let pair : Key × Key :=
    match p.val with
    | 0 => (0, 1)
    | 1 => (0, 2)
    | 2 => (0, 3)
    | 3 => (1, 2)
    | 4 => (1, 3)
    | _ => (2, 3)
  k == pair.1 || k == pair.2

def leftLoad (k : Key) : Int := if k = 1 then 2 else 0

/-- The stronger example in §5.1 hides keys 0 and 1 until withdrawal. -/
def leftRows (k : Key) (requiresWithdrawal : Bool) : List Int :=
  if requiresWithdrawal == (k == 0 || k == 1) then [leftLoad k] else []

def rightRows (p : Profile) (k : Key) (requiresWithdrawal : Bool) : List Int :=
  if requiresWithdrawal then [] else [if isHigh p k then 2 else 0]

def keys : List Key := [0, 1, 2, 3]
def beforeWithdrawal : List Bool := [false]
def afterWithdrawal : List Bool := [false, true]

/-- All currently joined rows, including their key and each party's own load. -/
def currentRows (p : Profile) : List (Key × Int × Int) :=
  keys.flatMap fun k =>
    (beforeWithdrawal.flatMap (leftRows k)).flatMap fun a =>
      (beforeWithdrawal.flatMap (rightRows p k)).map fun b => (k, a, b)

def futureUpper (p : Profile) : Option Int :=
  certificateUpper (summarize leftRows) (summarize (rightRows p)) keys afterWithdrawal

theorem same_current_rows : currentRows 3 = currentRows 1 := by decide

theorem different_withdrawn_upper : futureUpper 3 = some 4 ∧ futureUpper 1 = some 2 := by decide

/-- No decoder that retains all and only the current joined rows can always
answer the threshold-3 (3/4 in physical units) question after withdrawal. -/
theorem current_rows_insufficient :
    ¬ ∃ decode : List (Key × Int × Int) → Option Bool,
      ∀ p, decode (currentRows p) = upperVerdict 3 (futureUpper p) := by
  rintro ⟨decode, exactAt⟩
  have collision : upperVerdict 3 (futureUpper 3) = upperVerdict 3 (futureUpper 1) :=
    (exactAt 3).symm.trans ((congrArg decode same_current_rows).trans (exactAt 1))
  have distinct : upperVerdict 3 (futureUpper 3) ≠ upperVerdict 3 (futureUpper 1) := by decide
  exact distinct collision

/-- At a single key the recipient asks whether combined load is at most the
known left contribution plus one unit. This observes the right profile bit. -/
def response (p : Profile) (k : Key) : Option Bool :=
  upperVerdict (leftLoad k + 1)
    (certificateUpper (summarize leftRows) (summarize (rightRows p)) [k] afterWithdrawal)

theorem singleton_reads_profile :
    ∀ p : Profile, ∀ k : Key, response p k = some (!(isHigh p k)) := by decide

end Example
end ResponsibilityOS.Handoff
