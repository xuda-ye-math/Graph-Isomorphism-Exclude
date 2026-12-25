module

public import Isomorphism.LogSquared.LightRAM.RowVectors

@[expose] public section

/-! # Read the row endomorphism algebra in matrix-unit order -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position.Batches.Mixed GI.Selection GI.Primitive
open GI.Position.Equalizer GI.Tables Mixed.Cover GI.RAM.ShortRead

open GI.RAM.Auxiliary.SingleExponential GI.LogSquared.Positions.Mixed MulOpposite
open GI.RAM.Quartic
variable {α β : Type} {Γ : Context α} {Δ : Context β} {x r : α → Job} {aux : Solver}

open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows Module
open GI.LogSquared.Wide.Wire.CoordinatePlay

open PointBoard.Correction
attribute [local instance] Job.baseModule Job.baseTower

open GI.Position.Batches
attribute [local instance] Job.primeAlg Job.primeTower Job.rightTower

attribute [local instance] RowCut.subModule RowCut.subTower
namespace RowCut

variable (b : RowCut)

abbrev slotModule : Module (ZMod b.x.B.p) (RowEnd b.x.B.F b.U) :=
  Module.compHom _ (algebraMap _ b.x.B.F)
attribute [local instance] slotModule

abbrev slotTower : IsScalarTower (ZMod b.x.B.p) b.x.B.F (RowEnd b.x.B.F b.U) :=
  IsScalarTower.of_compHom _ _ _
attribute [local instance] slotTower

abbrev cols := Coordinates.fromBasis (tower b.x.B.e b.slotBasis)
abbrev endRow (T : RowEnd b.x.B.F b.U) := Elimination.row b.cols.tests T
abbrev operation (T : RowEnd b.x.B.F b.U) :=
  Elimination.rows b.rows.tests (b.rows.gens.map T.unop)

theorem slotEntry (T : RowEnd b.x.B.F b.U) (j : Fin (b.k*b.k)) :
    b.slotBasis.repr T j = b.subBasis.repr (T.unop (b.subBasis j.modNat)) j.divNat := by
  exact matrix_entry b.subBasis T.unop j

end RowCut

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
