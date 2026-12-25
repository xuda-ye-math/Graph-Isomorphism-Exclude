module

public import Isomorphism.LogSquared.LightRAM.Columns
public import Isomorphism.LogSquared.CoordinateRAM.PointTowerScalar

@[expose] public section

/-! # Pull the ambient probes back through an injective coordinate matrix -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula GI.RAM.Quartic GI.FiniteAlgebra Module ExtensionRows Elimination
open GI.LogSquared.Wide.Wire.CoordinatePlay

namespace FrameRows

variable {F : Type} [Field F] {n m k p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (e : Basis (Fin k) (ZMod p) F) (f : (Fin n → F) →ₗ[F] (Fin m → F))
    (hi : Function.Injective f)

abbrev tape (d : ℕ) := Coordinates.fromBasis (tower e (Pi.basisFun F (Fin d)))

def pull (hi : Function.Injective f) : Coordinates (ZMod p) (Fin n → F) where
  gens := (tape e n).gens
  tests := (tape e m).tests.map fun c => c.comp (f.restrictScalars (ZMod p))
  spans := (tape e n).spans
  separates := by
    intro x hx
    apply hi
    rw [map_zero]
    apply (tape e m).separates
    intro c hc
    exact hx _ (List.mem_map.mpr ⟨c,hc,rfl⟩)

theorem pull_row (x : Fin n → F) :
    Elimination.row (pull e f hi).tests x = Elimination.row (tape e m).tests (f x) := by
  simp only [Elimination.row,Elimination.values,pull,List.map_map]
  rfl

theorem pull_basis :
    Elimination.rows (pull e f hi).tests (Coordinates.fromBasis (Pi.basisFun F (Fin n))).gens =
      Elimination.rows (tape e m).tests (List.ofFn fun i => f (Pi.basisFun F (Fin n) i)) := by
  simp only [Elimination.rows,Elimination.values,pull,List.map_map,List.ofFn_eq_map,
    Coordinates.fromBasis,Function.comp_def]
  rfl

end FrameRows

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
