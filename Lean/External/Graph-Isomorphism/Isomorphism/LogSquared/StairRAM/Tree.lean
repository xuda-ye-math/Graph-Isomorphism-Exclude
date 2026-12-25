module

public import Isomorphism.LogSquared.StairRAM.Networks
public import Isomorphism.LogSquared.Feedback.Reindex

@[expose] public section

/-!
# Passing from the limited root alphabet to actual wire events

The subtype stores a bound on each child source. Forgetting that
certificate neither collapses duplicate requests nor adds an event
at the final transport of the reply.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback

open GI.Bound GI.Faithful.Ordinary
variable {c : Rules} {w e k : ℕ}

open GI.LogSquared.CoreRAM

namespace Job

variable {p r : ℕ} {P : Projections c w} {f : Responses}
    {y : α → Job}


universe i
variable {u : ℕ} (A : ∀ t, Tree.{i,i} (y t).F c w u)

def RootReplay (Γ : Context α) (P : Projections c w) (f : Responses) (e : ℕ) : Prop :=
  Plays Γ (fun t => events ((A t).program.execute (A t).root)
    (fun z : Limited (y t).F c w u => (y t).responses P f e z.val)
    (fun z : Limited (y t).F c w u => (y t).exchange P f e z.val))
    (fun t => (y t).j.encodeReply (cast (A t).result
      (((A t).program.execute (A t).root).run
        (fun z : Limited (y t).F c w u => (y t).responses P f e z.val))))

theorem tree_replay (h : RootReplay (Γ := Γ) A P f e) :
    Replay Γ y P f e (fun t => (A t).run) := by
  unfold Replay
  apply Plays.congr h
  · intro t
    dsimp only
    erw [Tree.run,events_reindex,Tree.internal,events_bind]
    simp only [events,Query.requests,List.flatMap_nil,List.append_nil]
  intro t
  dsimp only
  erw [Tree.run,Query.reindex_run,Tree.internal,Query.run_bind]
  rfl

end Job

end GI.LogSquared.Wide.Wire
end
