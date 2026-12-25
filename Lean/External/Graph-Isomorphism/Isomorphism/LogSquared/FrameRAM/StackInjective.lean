module

public import Isomorphism.LogSquared.FrameRAM.StackData
public import Isomorphism.LogSquared.FrameRAM.Ring

@[expose] public section

/-! # The coefficient action is detected already by the first frame -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open scoped GI.LogSquared.Positions.Mixed.Stack
namespace Stacks.Call
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower
variable (a : Call)

theorem detects : Function.Injective a.node.coeffMap := by
  intro x y he
  apply LinearMap.ext
  intro v
  apply Stack.frame_injective a.q.first
  have e : (Stack.frame a.q.first).comp x = (Stack.frame a.q.first).comp y :=
    DFunLike.congr_fun (congrArg MulOpposite.unop he) a.node.left
  exact DFunLike.congr_fun e v

end Stacks.Call

end GI.LogSquared.FrameRAM
end
