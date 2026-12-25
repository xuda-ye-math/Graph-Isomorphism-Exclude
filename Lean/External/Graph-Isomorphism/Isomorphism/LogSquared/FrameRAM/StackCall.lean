module

public import Isomorphism.LogSquared.FrameRAM.StackPost

@[expose] public section

/-! # A local stacked request with the exact recursive bases and group representation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.LogSquared.Wide.Wire.CoordinatePlay
open scoped GI.LogSquared.Positions.Mixed.Stack
namespace Stacks

structure Call where
  p : ℕ
  [prime : Fact p.Prime]
  Y : Type
  [finite : Fintype Y]
  [eqY : DecidableEq Y]
  z : Limits
  panel : Panel z
  K : Type
  [field : Field K]
  [finiteK : Finite K]
  [alg : Algebra (ZMod p) K]
  e : ℕ
  b : Basis (Fin e) (ZMod p) K
  G : Type
  [group : Group G]
  incl : G →* Full panel.T Y
  injective : Function.Injective incl
  degree : ℕ
  act : G →* Perm degree
  faithful : Function.Injective act
  seeds : Seeds G
  n : ℕ
  width : ℕ
  r : ℕ
  q : Blocks.Comparison K G n width r

namespace Call
attribute [instance] prime finite eqY field finiteK alg group
variable (a : Call)

abbrev V := Space a.K a.n a.r
abbrev ρ := Blocks.Twisted.projective a.q.correction a.q.pivot

def input : Instance a.p a.Y a.z where
  P := a.panel
  d := finrank (ZMod a.p) a.V
  Output := Stack.Reply a.q.request
  q := stacked (ZMod a.p) a.q a.incl a.injective a.seeds

def node : Node where
  p := a.p
  Y := a.Y
  z := a.z
  v := a.input
  B := ⟨a.e,a.r*a.r,a.r*a.n,a.b,Stack.matrices a.K a.r,basis a.K a.n a.r⟩
  degree := a.degree
  act := a.act
  faithful := a.faithful

theorem solutions : a.node.solutions = a.q.request := a.q.normalized_eq

theorem dimension : a.node.v.d = a.n * a.r * a.e := by
  rw [← a.node.dimension]
  change a.e * (a.r * a.n) = _
  ring

end Call
end Stacks

end GI.LogSquared.FrameRAM
end
