module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Restore.Action
public import GIMachine.Quartic.Affine.Scalars.Coordinates

@[expose] public section

/-!
# Coordinate order on the actual endomorphism basis

A numerical index is an output coordinate followed by an input
coordinate. Conjugation of a matrix unit is the product of one
entry of the inverse matrix and one entry of the forward matrix.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.RestoreRAM

open Formula Image GI.Faithful GI.RAM.ShortRead GI.RAM.Quartic
open GI.FiniteAlgebra (Coordinates)
open GI.FiniteAlgebra.Transport Module
open GI.Position GI.Position.Batches GI.Position.Equalizer
open EqualizerRAM Elimination

section

variable {p n : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (b : Basis (Fin n) (ZMod p) V)

abbrev unitsBasis := b.end.reindex finProdFinEquiv
abbrev units := Coordinates.fromBasis (unitsBasis b)

theorem matrix_entry (T : End (ZMod p) V) (j : Fin (n*n)) :
    (unitsBasis b).repr T j = b.repr (T (b j.modNat)) j.divNat := by
  let e : End (ZMod p) V →ₗ[ZMod p] ZMod p :=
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

theorem conjugate_entry (A : V ≃ₗ[ZMod p] V) (k j : Fin (n*n)) :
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

end
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.RestoreRAM

