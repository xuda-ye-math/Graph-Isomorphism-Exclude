module

public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Multiplicity
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section

/-!
# Endomorphisms of the multiplicity space

Postcomposition on the intertwiners identifies the relative centralizer
with the full matrix algebra of the multiplicity space.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose

open Module
open scoped TensorProduct

variable {F T U : Type} [Field F] [AddCommGroup T] [Module F T]
    [AddCommGroup U] [Module F U] (φ : End F T →ₐ[F] End F U)

variable [Module.Finite F T]

theorem on_columns {a b : End F U} (h : ∀ (m : multiplicity φ) (t : T),
    a (m.val t) = b (m.val t)) : a = b := by
  apply LinearMap.ext
  intro u
  rw [← evaluate_expand φ u,expand_apply,map_sum,map_sum,map_sum]
  simp only [evaluate_pure,h]

def relative : End F (multiplicity φ) →ₐ[F] End F U :=
  (LinearEquiv.conjAlgEquiv F (evaluateEquiv φ)).toAlgHom.comp
    (End.lTensorAlgHom F (multiplicity φ) T)

theorem relative_apply (a : End F (multiplicity φ)) (m : multiplicity φ) (t : T) :
    relative φ a (m.val t) = (a m).val t := by
  rw [← evaluateEquiv_pure φ t m]
  change evaluateEquiv φ (a.lTensor T ((evaluateEquiv φ).symm
    (evaluateEquiv φ (t ⊗ₜ[F] m)))) = _
  rw [LinearEquiv.symm_apply_apply,LinearMap.lTensor_tmul,evaluateEquiv_pure]

theorem relative_injective : Function.Injective (relative φ) := by
  intro a b h
  apply LinearMap.ext
  intro m
  apply Subtype.ext
  apply LinearMap.ext
  intro t
  rw [← relative_apply,← relative_apply,h]

theorem relative_commute (a : End F (multiplicity φ)) (A : End F T) :
    Commute (φ A) (relative φ a) := by
  apply on_columns φ
  intro m t
  rw [mul_apply_eq_comp,mul_apply_eq_comp,relative_apply,← intertwine,← intertwine,relative_apply]

theorem relative_range :
    (relative φ).range = Subalgebra.centralizer F (φ.range : Set (End F U)) := by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    apply (Subalgebra.mem_centralizer_iff F).mpr
    rintro _ ⟨A,rfl⟩
    exact relative_commute φ a A
  · intro b hb
    have h (m : multiplicity φ) : b.comp m.val ∈ multiplicity φ := by
      intro A t
      have hc : φ A * b = b * φ A := (Subalgebra.mem_centralizer_iff F).mp hb _ ⟨A,rfl⟩
      rw [LinearMap.comp_apply,LinearMap.comp_apply,intertwine,← mul_apply_eq_comp,← hc]
      rfl
    let c : End F (multiplicity φ) := ((LinearMap.compRight F b).comp
      (multiplicity φ).subtype).codRestrict _ h
    refine ⟨c,?_⟩
    change relative φ c = b
    exact on_columns φ fun m t => relative_apply φ c m t

end GI.Vector.Coordinates.Decompose
