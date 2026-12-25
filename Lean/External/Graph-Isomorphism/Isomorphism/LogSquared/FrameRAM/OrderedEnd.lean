module

public import Isomorphism.LogSquared.FrameRAM.OrderedSpace

@[expose] public section

/-! # Fix the ordering of coordinates in the induced endomorphism algebra -/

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
attribute [local instance] subModule subTower


variable (b : Sheet)

abbrev slotModule : Module (ZMod b.node.p) (RowEnd b.node.F b.U) :=
  Module.compHom _ (algebraMap _ b.node.F)
attribute [local instance] slotModule

abbrev slotTower : IsScalarTower (ZMod b.node.p) b.node.F (RowEnd b.node.F b.U) :=
  IsScalarTower.of_compHom _ _ _
attribute [local instance] slotTower

abbrev cols := Coordinates.fromBasis (ExtensionRows.tower b.node.B.field b.slotBasis)
abbrev endRow (T : RowEnd b.node.F b.U) := Elimination.row b.cols.tests T
abbrev operation (T : RowEnd b.node.F b.U) :=
  Elimination.rows b.subChart.tests (b.subChart.gens.map T.unop)

theorem slotEntry (T : RowEnd b.node.F b.U) (j : Fin (b.k*b.k)) :
    b.slotBasis.repr T j = b.subBasis.repr (T.unop (b.subBasis j.modNat)) j.divNat := by
  exact matrix_entry b.subBasis T.unop j




end Sheet

end Node

end GI.LogSquared.FrameRAM
end
