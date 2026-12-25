module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightInputs
public import Isomorphism.LogSquared.CoordinateRAM.PointStackRankCalls

@[expose] public section

/-! # Identify the native coordinates of the issued ticket with the computed cyclic basis -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack
namespace LightCall
attribute [local instance] dec finite prime algebra upper_finite
variable (c : LightCall)

open GI.RAM.ShortRead GI.Position.Equalizer GI.Position.WreathAction EqualizerRAM
variable {q : α → LightCall}

open GI.FiniteAlgebra.ExtensionRows PointBoard.Correction

abbrev Z := ZMod c.a.p
abbrev U := spaceAt c.a.D (Reached.space c.u) c.u.left c.l.k
abbrev rs := keptRows c.a.D c.d.layout c.a.s c.l.k (Reached.space c.u) c.u.left c.s.basis
abbrev base : Basis (Fin c.rs.length) c.u.F c.U := c.node.b

abbrev ground : Module c.Z c.u.V := Module.compHom _ (algebraMap c.Z c.u.F)
abbrev small : Module c.Z c.U := Module.compHom _ (algebraMap c.Z c.u.F)
attribute [local instance] ground small
abbrev fullTower : IsScalarTower c.Z c.u.F c.u.V := IsScalarTower.of_compHom _ _ _
abbrev smallTower : IsScalarTower c.Z c.u.F c.U := IsScalarTower.of_compHom _ _ _
attribute [local instance] fullTower smallTower

abbrev frame := Coordinates.fromBasis (tower c.s.field c.s.basis)
abbrev narrow := tower c.s.field c.base
abbrev rows := Coordinates.fromBasis c.narrow
abbrev inclusion := c.U.subtype.restrictScalars c.Z
abbrev vector (v : c.u.V) := Elimination.row c.frame.tests v
abbrev bundle (l : List c.u.V) := Elimination.rows c.frame.tests l

theorem basisAt (j : Fin c.rs.length) : (c.base j).val = c.rs.get j :=
  rowsBasis_apply c.rs (keptRows_spec c.a.D c.d.layout c.a.s c.l.k
    (Reached.space c.u) c.u.left c.s.basis).2.2
    (keptRows_spec c.a.D c.d.layout c.a.s c.l.k (Reached.space c.u) c.u.left c.s.basis).2.1 j

theorem native : (Coordinates.fromBasis c.base).gens.map c.U.subtype = c.rs := by
  change ((List.finRange c.rs.length).map c.base).map c.U.subtype = c.rs
  rw [List.map_map]
  have h : ⇑c.U.subtype ∘ c.base = c.rs.get := funext c.basisAt
  rw [h]
  exact List.map_get_finRange _

theorem expanded : c.rows.gens.map c.inclusion = ExtensionRows.expand c.s.field c.rs := by
  change ((List.finRange (c.rs.length*c.s.e)).map (tower c.s.field c.base)).map c.U.subtype = _
  rw [tower_rows,ExtensionRows.expand,ExtensionRows.expand]
  simp only [Transport.expandRows,List.map_flatMap,List.map_map,Function.comp_def,map_smul]
  conv => rhs; rw [← c.native,List.flatMap_map]

theorem row_eq (v : c.U) : c.root.row v = Elimination.row c.rows.tests v :=
  LightRAM.native_row c.s.field c.base v

end LightCall

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
