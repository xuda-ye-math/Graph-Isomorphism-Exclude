module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Evaluation.Node

@[expose] public section

/-!
# Coordinates of rectangular matrix units
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer
open GI.Vector.Affine.Frame.Coordinate


namespace Rectangle

variable {k U W : Type} {n m : ℕ} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup W] [Module k W] (r : Basis (Fin m) k U) (u : Basis (Fin n) k W)

abbrev basis := (r.linearMap u).reindex finProdFinEquiv

theorem entry (T : U →ₗ[k] W) (j : Fin (n*m)) :
    (basis r u).repr T j = u.repr (T (r j.modNat)) j.divNat := by
  let e : (U →ₗ[k] W) →ₗ[k] k :=
    { toFun := fun S => u.coord j.divNat (S (r j.modNat))
      map_add' := by intro S R; simp
      map_smul' := by intro c S; simp }
  have eq : (r.linearMap u).coord (j.divNat,j.modNat) = e := by
    apply (r.linearMap u).ext
    rintro ⟨a,b⟩
    change _ = u.coord j.divNat (r.linearMap u (a,b) (r j.modNat))
    rw [Basis.linearMap_apply_apply]
    by_cases h : b = j.modNat
    · subst b
      simp [Basis.coord_apply,Finsupp.single_apply]
    simp [Basis.coord_apply,h]
  rw [basis,Basis.repr_reindex_apply]
  exact DFunLike.congr_fun eq T

theorem unit_eq (i : Fin (n*m)) :
    basis r u i = (r.coord i.modNat).smulRight (u i.divNat) := by
  apply r.ext
  intro j
  rw [basis,Basis.reindex_apply,Basis.linearMap_apply_apply,LinearMap.smulRight_apply]
  change (if i.modNat = j then u i.divNat else 0) = _
  by_cases h : i.modNat = j
  · subst j
    simp
  simp [h]

theorem oneColumn (c : k) (t s : Fin n) :
    u.repr (c • u t) s = if t.val = s.val then c else 0 := by
  simp [Finsupp.single_apply,eq_comm]
  simp only [Fin.val_inj]


theorem product (i : Fin (n*n)) (j : Fin (n*m)) :
    (basis u u i).comp (basis r u j) =
      if i.modNat.val = j.divNat.val then basis r u (finProdFinEquiv (i.divNat,j.modNat))
      else 0 := by
  apply r.ext
  intro b
  rw [LinearMap.comp_apply,unit_eq r u j,LinearMap.smulRight_apply,map_smul]
  rw [basis,Basis.reindex_apply,Basis.linearMap_apply_apply]
  change r.coord j.modNat (r b) • (if i.modNat = j.divNat then u i.divNat else 0) = _
  simp only [Fin.val_inj]
  by_cases e : i.modNat = j.divNat
  · rw [ite_eq_left e,ite_eq_left e,Basis.reindex_apply,Equiv.symm_apply_apply,Basis.linearMap_apply_apply]
    by_cases h : j.modNat = b
    · subst b
      simp
    simp [h]
  rw [ite_eq_right e,ite_eq_right e,smul_zero,LinearMap.zero_apply]

end Rectangle

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

