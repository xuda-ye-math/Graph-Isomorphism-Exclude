module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreArray

@[expose] public section

/-! # Coordinates of expanded rows in the actual scalar restriction order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open GI.RAM.Quartic GI.FiniteAlgebra.Transport Module
open GI.FiniteAlgebra (Coordinates)
variable {p e m n : ℕ} [Fact p.Prime]
    {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [Algebra (ZMod p) K] [Module (ZMod p) V] [IsScalarTower (ZMod p) K V]
    (c : Basis (Fin e) (ZMod p) K) (b : Basis (Fin n) K V)

theorem axes_order (a b : ℕ) :
    axes a b = (List.finRange a).flatMap fun i => (List.finRange b).map (Prod.mk i) := rfl

abbrev expandedBasis := expanded (Coordinates.readBasis c) (Coordinates.readBasis b)

omit [Module (ZMod p) V] [IsScalarTower (ZMod p) K V] in
theorem expand_list (s : Fin m → V) :
    expandRows (Coordinates.readBasis c).gens ((List.finRange m).map s) =
      (axes m e).map (fun j => c j.2 • s j.1) := by
  rw [Coordinates.readBasis_eq]
  simp only [Coordinates.fromBasis,expandRows,axes_order,List.flatMap_map,
    List.map_flatMap,List.map_map,Function.comp_def]

theorem probes :
    (expandedBasis c b).tests = (axes n e).map
      (fun j => (c.coord j.2).comp ((b.coord j.1).restrictScalars (ZMod p))) := by
  rw [expandedBasis,Coordinates.readBasis_eq,Coordinates.readBasis_eq]
  simp only [expanded,Coordinates.fromBasis,axes_order,List.flatMap_map,
    List.map_flatMap,List.map_map,Function.comp_def]

theorem expandedRows (s : Fin m → V) :
    Elimination.rows (expandedBasis c b).tests
      (expandRows (Coordinates.readBasis c).gens ((List.finRange m).map s)) =
      Coeff.matrix (axes m e) (axes n e) (fun j k =>
        c.coord k.2 (c j.2 * b.coord k.1 (s j.1))) := by
  rw [probes,expand_list]
  simp only [Elimination.rows,Elimination.values,Coeff.matrix,List.map_map,Function.comp_def,
    LinearMap.comp_apply,LinearMap.restrictScalars_apply,map_smul,smul_eq_mul]

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
