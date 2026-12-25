module

public import GITheory.LogSquared.Models.EntryMap

@[expose] public section

/-!
# Changing the field of a quadratic model, including its derived group
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open GI.Simple.ClassicalBridge
variable {K : Type} [Field K] {n : ℕ} (e : F ≃+* K)
    (A : Matrix (Fin n) (Fin n) F)

theorem map_value (x : Fin n → F) :
    quadratic (A.map e) (e ∘ x) = e (quadratic A x) := by
  rw [quadratic_apply,quadratic_apply,← entry_vector]
  exact (e.toRingHom.map_dotProduct x _).symm

theorem polar_regular (h : (quadratic A).polarBilin.Nondegenerate) :
    (quadratic (A.map e)).polarBilin.Nondegenerate := by
  rw [polar_iff] at h ⊢
  intro x hx
  let v := e.symm ∘ x
  have he : x = e ∘ v := by funext i; simp [v]
  have hz : v = 0 := by
    apply h
    intro w
    have hw := hx (e ∘ w)
    have ha : x + e ∘ w = e ∘ (v+w) := by
      rw [he]
      funext i
      simp
    rw [ha,he,map_value,map_value,map_value,← map_sub,← map_sub] at hw
    exact e.injective (hw.trans (map_zero e).symm)
  rw [he,hz]
  funext i
  simp

theorem map_isometries :
    (matrixIsometries (quadratic A)).map (GeneralLinearGroup.mapEquiv _ e).toMonoidHom =
      matrixIsometries (quadratic (A.map e)) := by
  refine matrix_change e (fun M => ∀ v, quadratic A (M *ᵥ v) = quadratic A v)
    (fun M => ∀ v, quadratic (A.map e) (M *ᵥ v) = quadratic (A.map e) v) ?_
  intro M
  constructor
  · intro h x
    have he : x = e ∘ (e.symm ∘ x) := by funext i; simp
    rw [he,← entry_vector,map_value,map_value,h]
  · intro h x
    have hx := h (e ∘ x)
    rw [← entry_vector,map_value,map_value] at hx
    exact e.injective hx

theorem map_omega :
    Nonempty (matrixOmega (quadratic A) ≃* matrixOmega (quadratic (A.map e))) := by
  apply equivalent (GeneralLinearGroup.mapEquiv _ e)
  rw [matrixOmega,Subgroup.map_commutator,map_isometries]

end GI.LogSquared.Models

