module

public import Isomorphism.LogSquared.FrameRAM.OrderedTarget
public import Isomorphism.LogSquared.LightRAM.RowPreserve

@[expose] public section

/-! # Choose the independent orbit rows as coordinates for both endpoints -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.RAM.Auxiliary.SingleExponential GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.FiniteAlgebra.ExtensionRows MulOpposite
open GI.LogSquared.Wide.Wire.CoordinatePlay
open PointBoard.Correction
attribute [local instance] coeffAlg coeffTower oppTower
open scoped _root_.Classical

namespace Sheet
variable (b : Sheet)

abbrev rs := b.rows b.node.left

theorem spans : rowSpan b.node.F b.rs = b.U :=
  (b.R.spanRows_correct _ _ _ b.correct).2.2

theorem independent : LinearIndependent b.node.F b.rs.get :=
  (b.R.spanRows_correct _ _ _ b.correct).2.1

abbrev k := b.rs.length
abbrev subBasis : Basis (Fin b.k) b.node.F b.U := rowsBasis _ b.spans b.independent
abbrev slotBasis := rowEndBasis b.subBasis

abbrev subModule : Module (ZMod b.node.p) b.U := Module.compHom _ (algebraMap _ b.node.F)
attribute [local instance] subModule
abbrev subTower : IsScalarTower (ZMod b.node.p) b.node.F b.U :=
  IsScalarTower.of_compHom _ _ _
attribute [local instance] subTower

abbrev subPrime := ExtensionRows.tower b.node.B.field b.subBasis
abbrev subChart := Coordinates.fromBasis b.subPrime
abbrev row (v : b.U) := Elimination.row b.subChart.tests v
abbrev inclusion := b.U.subtype.restrictScalars (ZMod b.node.p)

theorem extendsAt (j : Fin b.k) : (b.subBasis j).val = b.rs.get j :=
  rowsBasis_apply _ b.spans b.independent j

theorem native : (Coordinates.fromBasis b.subBasis).gens.map b.U.subtype = b.rs := by
  change ((List.finRange b.k).map b.subBasis).map b.U.subtype = b.rs
  rw [List.map_map]
  have h : ⇑b.U.subtype ∘ b.subBasis = b.rs.get := funext b.extendsAt
  rw [h]
  exact List.map_get_finRange _

theorem expanded : b.subChart.gens.map b.inclusion = ExtensionRows.expand b.node.B.field b.rs := by
  change ((List.finRange (b.k*b.node.B.e)).map (ExtensionRows.tower b.node.B.field b.subBasis)).map b.U.subtype = _
  rw [tower_rows,ExtensionRows.expand,ExtensionRows.expand]
  simp only [Transport.expandRows,List.map_flatMap,List.map_map,Function.comp_def,map_smul]
  conv => rhs; rw [← b.native,List.flatMap_map]

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
