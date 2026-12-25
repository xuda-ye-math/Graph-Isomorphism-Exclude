module

public import Isomorphism.LogSquared.ReplayRAM.Questions
public import Isomorphism.LogSquared.ReplayRAM.Install

@[expose] public section

/-! # Separate paid local service packets from tested faithful proposals -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

open GI.RAM.Formula GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers

instance activeDecision (A : Source) (v : Visit) : Decidable (A.Active v) :=
  Nat.decLt (A.radius v.d) v.j.degree

abbrev Command (d : ℕ) := (Bits × Bits) ⊕ Faithful.Input d

def command (A : Source) (v : Visit) : Command v.d → Event
  | .inl z => ⟨true,true :: z.1,z.2⟩
  | .inr j => A.call v j

def proposed {d : ℕ} (x : Command d) : Option (Faithful.Input d) :=
  match x with
  | .inl _ => none
  | .inr j => some j

theorem calls (A : Source) (v : Visit) (l : List (Command v.d)) :
    Event.calls (l.map (command A v)) =
      Event.calls ((l.filterMap proposed).map (A.call v)) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    cases y with
    | inl z => exact ih
    | inr j =>
      simp only [List.filterMap_cons,proposed,List.map_cons,command]
      unfold Event.calls at *
      simp only [List.filterMap_cons,ih]

/-- The auxiliary packets can be interleaved with proposals. No proposal
may disappear from the list, even if the same packet occurred earlier. -/
structure ProgramPath (A : Source) where
  steps : ∀ v : Visit, A.Active v → List (Command v.d)
  trace : ∀ v h, (steps v h).filterMap proposed = (A.offers v h).map Subtype.val

namespace ProgramPath

variable {A : Source} (B : ProgramPath A) (v : Visit)

def path : List Event :=
  if h : A.Active v then (B.steps v h).map (command A v) else [A.direct v v.j]

def route : Routing A.fixed where
  path := B.path
  exact v := by
    rw [path]
    split
    · rename_i h
      rw [calls,B.trace,List.map_map]
      exact A.history v h
    · rename_i h
      unfold Source.Active at h
      unfold Source.deck
      rw [A.stop v.hd v.j (Nat.le_of_not_gt h)]
      rfl

end ProgramPath

end GI.LogSquared.Replay
end
