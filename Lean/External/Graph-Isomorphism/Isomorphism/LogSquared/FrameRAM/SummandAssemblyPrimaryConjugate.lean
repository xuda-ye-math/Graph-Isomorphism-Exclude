module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryRowsSimple
public import Isomorphism.LogSquared.FrameRAM.Images
public import Isomorphism.LogSquared.FrameRAM.Rows

@[expose] public section

/-! # Remove projective scalars by the endomorphism action over the prime field -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
open GI.RAM.Auxiliary.SingleExponential GI.Service
namespace Primary
open GI.RAM.First.Quartic.Inflation.Affine.Mixed GI.LogSquared.Wide.Wire.CoordinatePlay
open PointBoard.Correction GI.RAM.Auxiliary.SingleExponential.BasisRAM
namespace Conjugate
attribute [local instance] Node.restrict Node.tower coeffAlg coeffTower oppTower

variable (v : Node)
abbrev operators := End v.F v.V
abbrev module : Module v.Z (operators v) := Module.compHom _ (algebraMap v.Z v.F)
attribute [local instance] module
abbrev scalarTower : IsScalarTower v.Z v.F (operators v) := IsScalarTower.of_compHom _ _ _
attribute [local instance] scalarTower

abbrev units := unitsBasis v.B.space
abbrev coords := ExtensionRows.tower v.B.field (units v)
abbrev list (x : v.V) := expandRows (V := operators v)
  (Coordinates.readBasis v.B.field).gens (ProjectiveRight.endRows v.B.space (v.orbit x))
abbrev move := GI.FiniteAlgebra.Transport.restrict v.Z v.v.q.task.action.conjugation

theorem exact_set : {g | (move v).subspaces.act (rowSpan v.Z (list v v.left)) g =
    rowSpan v.Z (list v v.right)} = v.solutions := by
  rw [solutions,mixedSet_eq v.v.q.task.action v.B.coeff v.v.q.task.commutes]
  exact Set.ext fun g => (expandRows_iff (Coordinates.readBasis v.B.field)
    v.v.q.task.action.conjugation _ _ g).trans
      (v.v.q.task.action.endRows_iff v.B.space _ _ g)

variable (x : Request)

def linear : Equation (root x) :=
  letI : Module (ZMod x.w.p) (operators x.before) := module x.before
  { V := operators x.before
    space := module x.before
    n := x.before.B.n * x.before.B.n * x.before.B.e
    b := coords x.before
    E := {
      linear := move x.before
      delta := fun _ => 0
      law := fun _ _ => by rw [map_zero,zero_add]
      target := 0 } }

def compare : Rows (linear x) :=
  ⟨list x.before x.before.left,list x.before x.before.right⟩

theorem restore : (compare x).hit = x.before.solutions := exact_set x.before

end Conjugate
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
