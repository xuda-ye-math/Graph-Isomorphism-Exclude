module

public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Blocks
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section

/-!
# The relative centralizer in a nested pair of split matrix algebras

Pull the smaller algebra back to the natural space of the larger
one, evaluate its intertwiners, and push the resulting blocks forward.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose

open Module
open scoped TensorProduct

variable {F T U : Type} [Field F] [AddCommGroup T] [Module F T]
    [AddCommGroup U] [Module F U] (φ : End F T →ₐ[F] End F U)

variable [Module.Finite F T] [Module.Finite F U] {W : Type} [AddCommGroup W] [Module F W]
    (k : End F U →ₐ[F] End F W)

omit [Module.Finite F U] in
private theorem map_relative (hk : Function.Injective k) :
    (k.comp (relative φ)).range =
      k.range ⊓ Subalgebra.centralizer F ((k.comp φ).range : Set (End F W)) := by
  rw [AlgHom.range_comp,relative_range]
  apply le_antisymm
  · rintro _ ⟨u,hu,rfl⟩
    refine ⟨⟨u,rfl⟩,?_⟩
    apply (Subalgebra.mem_centralizer_iff F).mpr
    rintro _ ⟨x,rfl⟩
    change k (φ x) * k u = k u * k (φ x)
    rw [← map_mul,← map_mul]
    exact congrArg k ((Subalgebra.mem_centralizer_iff F).mp hu _ ⟨x,rfl⟩)
  · rintro _ ⟨⟨u,rfl⟩,hu⟩
    refine ⟨u,?_,rfl⟩
    apply (Subalgebra.mem_centralizer_iff F).mpr
    rintro _ ⟨x,rfl⟩
    apply hk
    rw [map_mul,map_mul]
    exact (Subalgebra.mem_centralizer_iff F).mp hu _ ⟨x,rfl⟩

private theorem standardize (S : Type) [AddCommGroup S] [Module F S] [Module.Finite F S]
    (f : End F S →ₐ[F] End F W) (hi : Function.Injective f) :
    ∃ n : ℕ, ∃ g : End F (Fin n → F) →ₐ[F] End F W,
      Function.Injective g ∧ g.range = f.range := by
  let e := LinearEquiv.conjAlgEquiv F (finBasis F S).equivFun.symm
  refine ⟨finrank F S,f.comp e.toAlgHom,hi.comp e.injective,?_⟩
  apply le_antisymm (AlgHom.range_comp_le_range _ _)
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,rfl⟩ := e.surjective x
  exact ⟨y,rfl⟩

private theorem relative_matrix (hk : Function.Injective k) :
    ∃ n : ℕ, ∃ f : End F (Fin n → F) →ₐ[F] End F W,
      Function.Injective f ∧
      f.range = k.range ⊓ Subalgebra.centralizer F ((k.comp φ).range : Set (End F W)) ∧
      (k.comp φ).range ⊔ f.range = k.range := by
  obtain ⟨n,f,hi,hr⟩ := standardize (multiplicity φ) (k.comp (relative φ))
    (hk.comp (relative_injective φ))
  refine ⟨n,f,hi,hr.trans (map_relative φ k hk),?_⟩
  rw [hr,AlgHom.range_comp,AlgHom.range_comp,← Algebra.map_sup,relative_generates,
    Algebra.map_top]

theorem nested {A B : Subalgebra F (End F W)} {m n : ℕ}
    (hA : End F (Fin m → F) ≃ₐ[F] A) (hB : End F (Fin n → F) ≃ₐ[F] B) (hAB : A ≤ B) :
    ∃ d : ℕ, ∃ f : End F (Fin d → F) →ₐ[F] End F W,
      Function.Injective f ∧ f.range = B ⊓ Subalgebra.centralizer F (A : Set (End F W)) ∧
      A ⊔ f.range = B := by
  let k := B.val.comp hB.toAlgHom
  let φ := hB.symm.toAlgHom.comp ((Subalgebra.inclusion hAB).comp hA.toAlgHom)
  have hk : Function.Injective k := Subtype.val_injective.comp hB.injective
  have hrB : k.range = B := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact (hB x).property
    · intro b hb
      obtain ⟨x,hx⟩ := hB.surjective ⟨b,hb⟩
      exact ⟨x,congrArg Subtype.val hx⟩
  have hap (x : End F (Fin m → F)) : k (φ x) = (hA x).val := by
    change (hB (hB.symm (Subalgebra.inclusion hAB (hA x)))).val = _
    rw [hB.apply_symm_apply]
    rfl
  have hrA : (k.comp φ).range = A := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      change k (φ x) ∈ A
      rw [hap]
      exact (hA x).property
    · intro a ha
      obtain ⟨x,hx⟩ := hA.surjective ⟨a,ha⟩
      exact ⟨x,(hap x).trans (congrArg Subtype.val hx)⟩
  have h := relative_matrix φ k hk
  rw [hrA,hrB] at h
  exact h

end GI.Vector.Coordinates.Decompose
