module

public import Isomorphism.LogSquared.FrameRAM.FactorVisible

@[expose] public section

/-! # Normalize every simple factor using its computed column basis -/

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

abbrev grid : R ≃+* ProductRing L.K L.degree :=
  L.chart.toRingEquiv.trans (RingEquiv.piCongrRight (fun i => (L.normalize i).toRingEquiv))

theorem grid_entry (x : R) :
    L.grid x j = Natural.display (L.basis j) ((L.factor j).get x) := rfl

def unit (r s : Fin (L.degree j)) :=
  (L.factor j).put (axisUnit (Natural.standard (L.basis j)) r s)

theorem grid_unit (r s : Fin (L.degree j)) :
    L.grid (L.unit j r s) = Pi.single j (Matrix.single r s 1) := by
  funext i
  by_cases he : i = j
  · subst i
    rw [grid_entry,unit,(L.factor j).back _,Pi.single_eq_same]
    ext a c
    rw [Natural.display,cell_unit,Matrix.single_apply]
    simp only [eq_comm]
  · let v := (L.conversion j).symm (axisUnit (Natural.standard (L.basis j)) r s)
    change L.normalize i (L.chart (L.chart.symm (Pi.single j v)) i) = _
    rw [AlgEquiv.apply_symm_apply,Pi.single_eq_of_ne he,map_zero,Pi.single_eq_of_ne he]

end Layout
end Splitting

end GI.LogSquared.FrameRAM
end
