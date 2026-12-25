module

public import Isomorphism.LogSquared.FrameRAM.HomogeneousEnds
public import Isomorphism.LogSquared.FrameRAM.StackRoute

@[expose] public section

/-! # A scalar comparison with the concrete bases of the difference problem -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.Auxiliary.SingleExponential.Linearization
open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Blocks.Sections Double.Base
namespace Homogeneous

structure Call where
  p : ℕ
  [prime : Fact p.Prime]
  W : Type
  [additive : AddCommGroup W]
  [space : Module (ZMod p) W]
  n : ℕ
  b : Basis (Fin n) (ZMod p) W
  G : Type
  [group : Group G]
  u : Stacks.Route G
  move : LinearRight (ZMod p) G (W × ZMod p)
  goal : W

attribute [instance] Call.prime Call.additive Call.space Call.group
namespace Call
variable (a : Call)

abbrev V := a.W × ZMod a.p

abbrev finite : Module.Finite (ZMod a.p) a.W := Module.Finite.of_basis a.b
attribute [local instance] finite

abbrev request := Lifts.ofLinear a.move (0,1) (a.goal,1)

def input : Instance a.p a.u.Y a.u.z where
  P := a.u.panel
  d := finrank (ZMod a.p) a.V
  Output := a.request.Reply
  q := differenceJob (ZMod a.p) a.request a.u.incl a.u.injective a.u.seeds

def node : Node where
  p := a.p
  Y := a.u.Y
  z := a.u.z
  v := a.input
  B := ⟨1,1,a.n+1,Double.Base.prime a.p,scalar a.p a.W,joined a.b⟩
  degree := a.u.degree
  act := a.u.act
  faithful := a.u.faithful

theorem dimension : a.node.v.d = a.n + 1 := by
  rw [← a.node.dimension]
  exact one_mul _

theorem solutions : a.node.solutions = a.request.solutions := rfl

end Call
end Homogeneous

end GI.LogSquared.FrameRAM
end
