module

public import GIReduce.LogSquared.Positions.TreePassiveInstance
public import Isomorphism.LogSquared.CoordinateRAM.PointTowerDirect
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply

@[expose] public section

/-! # Carry an ordered faithful representation alongside a cyclic comparison -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

structure Node where
  p : ℕ
  [prime : Fact p.Prime]
  Y : Type
  [finite : Fintype Y]
  [eqY : DecidableEq Y]
  z : Limits
  v : Instance p Y z
  B : Bases v
  degree : ℕ
  act : v.q.H →* Perm degree
  faithful : Function.Injective act

attribute [instance] Node.prime Node.finite Node.eqY

namespace Node
variable (a : Node)

abbrev Z := ZMod a.p
abbrev F := a.v.q.F
abbrev V := a.v.q.V
abbrev H := a.v.q.H
abbrev C := a.v.q.C
abbrev restrict : Module a.Z a.V := Module.compHom _ (algebraMap a.Z a.F)
attribute [local instance] restrict
abbrev tower : IsScalarTower a.Z a.F a.V := IsScalarTower.of_compHom _ _ _
attribute [local instance] tower

abbrev tape := Coordinates.fromBasis (ExtensionRows.tower a.B.field a.B.space)
abbrev put := Elimination.row a.tape.tests
abbrev seeds := a.v.q.seeds.entries
abbrev left := a.v.q.x
abbrev right := a.v.q.y
abbrev operator (g : a.H) := a.v.q.task.action.act g
abbrev coefficient (j : Fin a.B.m) (x : a.V) := MulOpposite.op (a.B.coeff j) • x
abbrev solutions := mixedSet a.v.q.task.action a.C a.left a.right
abbrev output := Solvable.reply a.act

theorem dimension : a.B.e * a.B.n = a.v.d := Bases.size _ _
theorem seed_top : listGroup a.seeds = ⊤ := a.v.q.seeds.top

end Node

end GI.LogSquared.FrameRAM
end
