module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreEnds

@[expose] public section

/-! # Matrix units over the coefficient field before restriction to the prime field -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open Module

/- Generalize the formulas in Mixed.Restore.End before reading prime-field coordinates. -/
variable {F : Type} [Field F] {n : ℕ} {V : Type} [AddCommGroup V] [Module F V]
    (b : Basis (Fin n) F V)

abbrev unitsBasis := b.end.reindex finProdFinEquiv

theorem matrix_entry (T : End F V) (j : Fin (n*n)) :
    (unitsBasis b).repr T j = b.repr (T (b j.modNat)) j.divNat := by
  let e : End F V →ₗ[F] F :=
    { toFun := fun S => b.coord j.divNat (S (b j.modNat))
      map_add' := by intro S R; simp
      map_smul' := by intro c S; simp }
  have eq : b.end.coord (j.divNat,j.modNat) = e := by
    apply b.end.ext
    rintro ⟨r,s⟩
    change _ = b.coord j.divNat (b.end (r,s) (b j.modNat))
    rw [Basis.end_apply_apply]
    by_cases hs : s = j.modNat
    · subst s
      simp [Basis.coord_apply,Finsupp.single_apply]
    simp [Basis.coord_apply,hs]
  rw [unitsBasis,Basis.repr_reindex_apply]
  exact DFunLike.congr_fun eq T

theorem unit_eq (k : Fin (n*n)) :
    unitsBasis b k = (b.coord k.modNat).smulRight (b k.divNat) := by
  apply b.ext
  intro j
  rw [unitsBasis,Basis.reindex_apply,Basis.end_apply_apply,LinearMap.smulRight_apply]
  change (if k.modNat = j then b k.divNat else 0) = _
  by_cases h : k.modNat = j
  · subst j
    simp
  simp [h]

theorem conjugate_entry (A : V ≃ₗ[F] V) (k j : Fin (n*n)) :
    (unitsBasis b).repr (A.conj (unitsBasis b k)) j =
      b.repr (A.symm (b j.modNat)) k.modNat * b.repr (A (b k.divNat)) j.divNat := by
  rw [matrix_entry,LinearEquiv.conj_apply_apply,unit_eq,LinearMap.smulRight_apply,
    map_smul,map_smul,Finsupp.smul_apply,smul_eq_mul,Basis.coord_apply]

theorem rank_entry (v : V) (k : Fin n) (j : Fin (n*n)) :
    (unitsBasis b).repr ((b.coord k).smulRight v) j =
      if k.val = j.modNat.val then b.repr v j.divNat else 0 := by
  rw [matrix_entry,LinearMap.smulRight_apply,Basis.coord_apply,Basis.repr_self,
    Finsupp.single_apply]
  simp only [Fin.val_inj]
  by_cases h : k = j.modNat
  · simp [h]
  simp [h, Ne.symm h]

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
