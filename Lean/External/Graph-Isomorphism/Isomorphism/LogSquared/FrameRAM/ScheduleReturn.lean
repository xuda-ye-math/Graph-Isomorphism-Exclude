module

public import Isomorphism.LogSquared.FrameRAM.ScheduleNodes
public import Isomorphism.LogSquared.FrameRAM.Short

@[expose] public section

/-! # Restore the shifted answer on the original tail group -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open Blocks Blocks.Motion Blocks.Sections
namespace Bands
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    [Algebra (ZMod p) A] {M : Layer A (ZMod p) G}
open GI.LogSquared.FrameRAM.Splitting Splitting.Reduction
attribute [local instance] finiteResidue
variable {N : Subgroup G} [N.Normal] [Finite A]

namespace Record
variable [Finite G] {b : ℕ} (z : Record M N b)

variable (q : z.Key) (v : Stacks.Host G)

def reply (a : Stack.Reply (z.child q v).node.solutions) :
    Stack.Reply (z.site q).request :=
  ⟨a.answer, a.sound.trans (z.specification q v), a.short⟩

def send (a : Stack.Reply (z.site q).request) :=
  Dispatch.Result.shift (z.d.locked z.H (z.source q)).subtype (z.lift q) a.answer

end Record
end Bands

end GI.LogSquared.FrameRAM
end
