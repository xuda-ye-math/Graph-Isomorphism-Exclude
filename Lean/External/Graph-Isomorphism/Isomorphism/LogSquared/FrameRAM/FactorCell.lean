module

public import Isomorphism.LogSquared.FrameRAM.FactorEntries

@[expose] public section

/-! # Scale a recovered matrix unit by any displayed element of the center -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.Auxiliary.SingleExponential.Operators.LabelOrder
open GI.Auxiliary.Residue
open Blocks.Motion
namespace Splitting
namespace Layout
variable {p n : ℕ} [Fact p.Prime] {R : Type} [Ring R] [Algebra (ZMod p) R]
    [Finite R] [IsSemisimpleRing R] {b : Basis (Fin n) (ZMod p) R}
    (L : Layout b) (j : Index b)
open GI.LogSquared.Coordinates.Native.Corners GI.LogSquared.Coordinates.Native.TensorIndex
open GI.LogSquared.Wide.Wire.CoordinatePlay.CornerPlay

def scaled (r s : Fin (L.degree j)) (a : L.K j) :=
  (L.factor j).put (a • axisUnit (Natural.standard (L.basis j)) r s)

theorem grid_scaled (r s : Fin (L.degree j)) (a : L.K j) :
    L.grid (L.scaled j r s a) = Blocks.Motion.cell L.K L.degree j r s a := by
  funext i
  by_cases he : i = j
  · subst i
    have u := congrFun (L.grid_unit j r s) j
    rw [grid_entry,unit,(L.factor j).back _,Pi.single_eq_same] at u
    rw [grid_entry,scaled,(L.factor j).back _,map_smul,u,Blocks.Motion.cell,Pi.single_eq_same]
    rw [Matrix.smul_single,smul_eq_mul,mul_one]
  · let v := (L.conversion j).symm (a • axisUnit (Natural.standard (L.basis j)) r s)
    change L.normalize i (L.chart (L.chart.symm (Pi.single j v)) i) = _
    rw [AlgEquiv.apply_symm_apply,Pi.single_eq_of_ne he,map_zero,Blocks.Motion.cell,Pi.single_eq_of_ne he]

end Layout
end Splitting

end GI.LogSquared.FrameRAM
end
