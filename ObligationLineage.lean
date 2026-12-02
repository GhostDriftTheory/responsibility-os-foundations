import Std

/-!
# Obligation history and the resource gate

This module formalizes the obligation-history invariant in §5 of
`research_report_ja.md` and the resource gate in `verify_responsibility_handoff.py`.
A policy supplies externally verified tokens, tied to their source and their complete
target set or closing generation. The model starts from declared open obligations.
-/

namespace ResponsibilityOS.Lineage

structure Duty where
  subject : String
  generation : Nat
  owner : String
  task : String
  deriving DecidableEq, Repr

structure Epoch where
  generation : Nat
  duties : List Duty
  inGeneration : ∀ d ∈ duties, d.generation = generation

/-- The target predicate denotes the entire target set, independently of list order. -/
structure Policy where
  transfer : String → Duty → (Duty → Prop) → Prop
  close : String → Duty → Nat → Prop

inductive Action where
  | transfer (token : String) (targets : List Duty)
  | close (token : String)

def Authorized (p : Policy) (next : Epoch) (source : Duty) : Action → Prop
  | .transfer token targets =>
    (∃ t, t ∈ targets) ∧ p.transfer token source (fun t => t ∈ targets) ∧
    ∀ t ∈ targets, t ∈ next.duties ∧ t.subject = source.subject
  | .close token => p.close token source next.generation

/-- One accepted proposal. There is exactly one action for each old duty, and each
action is authorized. Distinct old duties can share targets; new duties can also arise. -/
structure Step (p : Policy) (old next : Epoch) where
  successor : next.generation = old.generation + 1
  action : Duty → Option Action
  coverage : ∀ d, d ∈ old.duties ↔ ∃ a, action d = some a
  authorized : ∀ d a, action d = some a → Authorized p next d a

inductive Endpoint where
  | openDuty (duty : Duty)
  | closed (source : Duty) (generation : Nat) (token : String)
  deriving DecidableEq, Repr

def Sound (p : Policy) (e : Epoch) : Endpoint → Prop
  | .openDuty d => d ∈ e.duties
  | .closed d g token => p.close token d g ∧ g = d.generation + 1

/-- A terminal endpoint retains the exact source, generation, and closing token. -/
def Step.destinations {p : Policy} {old next : Epoch}
    (s : Step p old next) : Endpoint → List Endpoint
  | x@(.closed ..) => [x]
  | .openDuty d =>
    match s.action d with
    | none => []
    | some (.close token) => [.closed d next.generation token]
    | some (.transfer _ targets) => targets.map Endpoint.openDuty

theorem step_sound {p : Policy} {old next : Epoch} (s : Step p old next)
    {x y : Endpoint} (hx : Sound p old x) (hy : y ∈ s.destinations x) :
    Sound p next y := by
  cases x with
  | closed d g token =>
    have eq : y = .closed d g token := by simpa [Step.destinations] using hy
    subst y
    exact hx
  | openDuty d =>
    obtain ⟨a, ha⟩ := (s.coverage d).mp hx
    have h := s.authorized d a ha
    cases a with
    | close token =>
      have eq : y = .closed d next.generation token := by
        simpa [Step.destinations, ha] using hy
      subst y
      exact ⟨h, s.successor.trans (congrArg (fun n => n + 1) (old.inGeneration d hx).symm)⟩
    | transfer token targets =>
      obtain ⟨t, hmem, eq⟩ := List.mem_map.mp (by simpa [Step.destinations, ha] using hy :
        y ∈ targets.map Endpoint.openDuty)
      subst y
      exact (h.2.2 t hmem).1

theorem step_has_destination {p : Policy} {old next : Epoch} (s : Step p old next)
    {x : Endpoint} (hx : Sound p old x) : ∃ y, y ∈ s.destinations x := by
  cases x with
  | closed d g token => exact ⟨.closed d g token, by simp [Step.destinations]⟩
  | openDuty d =>
    obtain ⟨a, ha⟩ := (s.coverage d).mp hx
    have h := s.authorized d a ha
    cases a with
    | close token => exact ⟨.closed d next.generation token, by simp [Step.destinations, ha]⟩
    | transfer token targets =>
      obtain ⟨t, ht⟩ := h.1
      exact ⟨.openDuty t, by simpa [Step.destinations, ha] using ht⟩

/-- A history retains each accepted step with its original evidence and both epochs. -/
inductive History (p : Policy) : Epoch → Epoch → Type where
  | done {e : Epoch} : History p e e
  | next {first middle last : Epoch} :
    Step p first middle → History p middle last → History p first last

/-- The first endpoint is retained as an argument even if distinct routes later merge. -/
def Follows {p : Policy} {first last : Epoch} :
    History p first last → Endpoint → Endpoint → Prop
  | .done, x, y => x = y
  | .next s tail, x, y => ∃ z, z ∈ s.destinations x ∧ Follows tail z y

/-- Every path ends in an open obligation at the final epoch or a verified termination
of its exact source. No bound is imposed on the number of epochs. -/
theorem history_sound {p : Policy} {first last : Epoch} (h : History p first last)
    {x y : Endpoint} (hx : Sound p first x) (path : Follows h x y) : Sound p last y := by
  induction h generalizing x y with
  | done => exact (show x = y from path) ▸ hx
  | next s tail ih =>
    obtain ⟨z, hs, hr⟩ := path
    exact ih (step_sound s hx hs) hr

/-- No open path can disappear silently, including any individual branch of a split. -/
theorem history_has_endpoint {p : Policy} {first last : Epoch} (h : History p first last)
    {x : Endpoint} (hx : Sound p first x) : ∃ y, Follows h x y ∧ Sound p last y := by
  induction h generalizing x with
  | done => exact ⟨x, rfl, hx⟩
  | next s tail ih =>
    obtain ⟨z, hs⟩ := step_has_destination s hx
    obtain ⟨y, hp, hy⟩ := ih (step_sound s hx hs)
    exact ⟨y, ⟨z, hs, hp⟩, hy⟩

theorem each_branch_continues {p : Policy} {first middle last : Epoch}
    (s : Step p first middle) (tail : History p middle last) {x z : Endpoint}
    (hx : Sound p first x) (hz : z ∈ s.destinations x) :
    ∃ y, Follows tail z y ∧ Follows (.next s tail) x y ∧ Sound p last y := by
  obtain ⟨y, hp, hy⟩ := history_has_endpoint tail (step_sound s hx hz)
  exact ⟨y, hp, ⟨z, hz, hp⟩, hy⟩

/-- Two independently declared duties that merge keep a route from each source
to the same final endpoint, including when the common successor is later closed. -/
theorem merge_preserves_sources {p : Policy} {first middle last : Epoch}
    (s : Step p first middle) (tail : History p middle last) {a b shared : Duty}
    (ha : a ∈ first.duties) (fromA : .openDuty shared ∈ s.destinations (.openDuty a))
    (fromB : .openDuty shared ∈ s.destinations (.openDuty b)) :
    ∃ y, Follows (.next s tail) (.openDuty a) y ∧
         Follows (.next s tail) (.openDuty b) y ∧ Sound p last y := by
  obtain ⟨y, path, hy⟩ :=
    history_has_endpoint tail (step_sound s (x := .openDuty a) ha fromA)
  exact ⟨y, ⟨.openDuty shared, fromA, path⟩, ⟨.openDuty shared, fromB, path⟩, hy⟩

/-- Subsequent histories cannot change the source, generation, or token of a closure. -/
theorem terminal_persists {p : Policy} {first last : Epoch} (h : History p first last)
    (d : Duty) (g : Nat) (token : String) (y : Endpoint) :
    Follows h (.closed d g token) y ↔ y = .closed d g token := by
  induction h with
  | done => exact eq_comm
  | next s tail ih =>
    simpa [Follows, Step.destinations] using ih

inductive ResourceStatus where
  | pass | fail | pending
  deriving DecidableEq

structure Boundary where
  epochChanged : Bool
  linkedResource : Bool
  scopeChanged : Bool
  resourceStatus : ResourceStatus

def Boundary.needsRecheck (b : Boundary) : Bool :=
  b.epochChanged && b.linkedResource && b.scopeChanged

def Boundary.resourceReady (b : Boundary) : Bool :=
  !b.needsRecheck || decide (b.resourceStatus = .pass)

/-- The numeric query already has compatible cases; eligibility includes adoption
and authority at the action. The other flags have the same meanings as in the Python model. -/
def canFinalize (eligible executionRecord effectRecord openObligation : Bool)
    (b : Boundary) : Bool :=
  eligible && executionRecord && effectRecord && !openObligation && b.resourceReady

/-- With the three flags set, both an unsuccessful and an outstanding resource check
block result finalization, regardless of the other responsibility evidence. -/
theorem recheck_blocks_finalization (b : Boundary) (eligible execution effect openDuty : Bool)
    (epoch : b.epochChanged = true) (linked : b.linkedResource = true)
    (scope : b.scopeChanged = true) (hstatus : b.resourceStatus ≠ .pass) :
    canFinalize eligible execution effect openDuty b = false := by
  simp [canFinalize, Boundary.resourceReady, Boundary.needsRecheck, epoch, linked, scope, hstatus]

/-- When the other prerequisites are met, the modeled gate is exact in both directions. -/
theorem resource_gate_exact (b : Boundary) :
    canFinalize true true true false b = true ↔
      (b.needsRecheck = false ∨ b.resourceStatus = .pass) := by
  cases b with
  | mk epoch linked scope status =>
    cases epoch <;> cases linked <;> cases scope <;> cases status <;> decide

end ResponsibilityOS.Lineage
