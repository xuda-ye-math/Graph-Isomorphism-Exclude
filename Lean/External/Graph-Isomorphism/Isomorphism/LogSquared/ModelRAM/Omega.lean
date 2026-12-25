module

public import Isomorphism.LogSquared.ModelRAM.Isometries

@[expose] public section

/-! # The exact derived isometry table of a quadratic candidate -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open Matrix
open scoped MatrixGroups
open GI.Simple.ClassicalBridge

variable {b : Format} {k : ℕ} {u : α → Format} {m : α → ℕ}
    {A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (u i).K}

def omegaGroup (b : Format) {k : ℕ} (M : Matrix (Fin k) (Fin k) b.K) : Presentation :=
  ⟨matrixOmega (Models.value M),inferInstance,inferInstance,orthogonalTable b.table M⟩

def omegaMap (b : Format) {k : ℕ} (M : Matrix (Fin k) (Fin k) b.K) :
    RepresentationOf b k (omegaGroup b M) :=
  (standardMap b k).inside (matrixOmega (Models.value M)) (orthogonalTable b.table M)

theorem Grid.orthogonal (h : Grid Γ u m A) (s : Space Γ u m) (pos : ∀ i, 0 < m i) :
    CoordinateTable Γ u m (fun i => omegaGroup (u i) (A i))
      (fun i => omegaMap (u i) (A i)) :=
  (s.standardTable pos).derive (fun i => matrixIsometries (Models.value (A i)))
    (fun i => isometries (u i) (A i)) (isometry_table h s pos)

end GI.LogSquared.Wide.Wire.ModelPlay
end
