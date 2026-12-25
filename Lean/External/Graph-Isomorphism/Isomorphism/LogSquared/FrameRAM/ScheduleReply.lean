module

public import Isomorphism.LogSquared.FrameRAM.ScheduleReturn

@[expose] public section

/-! # Compress a solved normalized stack directly in the representation of its caller -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Stacks
variable {a : α → Call}

theorem Call.solved (u : Node.Solved Γ (fun i => (a i).node))
    (hn : Num Γ (fun i => (a i).degree)) :
    ∃ r : ∀ i, Stack.Reply (a i).q.request,
      Word Γ (fun i => Solvable.reply (a i).act (r i).answer) := by
  obtain ⟨r,hr⟩ := u.shortReply hn
  exact ⟨fun i => ⟨(r i).answer,(r i).sound.trans (a i).solutions,(r i).short⟩,hr⟩

end Stacks

end GI.LogSquared.FrameRAM
end
