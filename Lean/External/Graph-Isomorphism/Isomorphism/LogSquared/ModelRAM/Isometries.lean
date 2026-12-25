module

public import Isomorphism.LogSquared.ModelRAM.Derived

@[expose] public section

/-! # The full isometry subgroup in the defining quadratic coordinates -/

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

def isometries (b : Format) {k : ℕ} (M : Matrix (Fin k) (Fin k) b.K) :
    CoverTable (matrixIsometries (Models.value M)) :=
  (ambient b.table (Equiv.refl (Fin k))).close (preserves b.table M)
    (fun g => ∀ x, Models.value M (g.val *ᵥ x) = Models.value M x)
    (fun g => by
      rw [preserves_iff]
      simp only [quadratic_apply,Models.value])

theorem isometry_table (h : Grid Γ u m A) (s : Space Γ u m) (pos : ∀ i, 0 < m i) :
    let H := fun i => matrixIsometries (Models.value (A i))
    let v := fun i => isometries (u i) (A i)
    CoordinateTable Γ u m (fun i => (standard (u i) (m i)).inside (H i) (v i))
      (fun i => (standardMap (u i) (m i)).inside (H i) (v i)) := by
  let w := s.standardTable pos
  let n := fun i => (standard (u i) (m i)).n
  let P := fun i (g : GL (Fin (m i)) (u i).K) =>
    ∀ x, Models.value (A i) (g.val *ᵥ x) = Models.value (A i) x
  let test := fun i => Models.preserves (u i).table (A i)
  have ok (i) (g) : test i g = true ↔ P i g := by
    unfold test
    rw [Models.preserves_iff]
    simp only [P,Models.quadratic_apply,Models.value]
  have t := (h.lift n).preserves w.entries (s.lift n)
  have b := w.close test P ok (t.congr fun z =>
    congrArg bit (propext (Models.preserves_iff (u z.1).table (A z.1) _)).symm)
  exact b

end GI.LogSquared.Wide.Wire.ModelPlay
end
