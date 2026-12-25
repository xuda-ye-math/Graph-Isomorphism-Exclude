module

public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.ChangeSystem

@[expose] public section

/-!
# Naturality of the local projective lifts

The lift in the extended system intertwines the extension of each old
matrix. Since these matrices generate the full endomorphism algebra,
the two lifts are proportional.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose

open Module GI.Vector.Affine.Frame GI.FiniteAlgebra
open scoped TensorProduct

namespace System

variable {X G K U : Type} [Field K] [AddCommGroup U] [Module K U] [Group G]
    {ρ : LinearRight K G U} {π : G →* Equiv.Perm X} {n : X → ℕ}
    (S : System ρ π (fun i => Fin (n i) → K))
    (E : Type) [Field E] [Algebra K E]

private theorem base_conj {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (L : V ≃ₗ[K] W) (A : End K V) :
    LinearEquiv.conjAlgEquiv E (L.baseChange K E V W) (A.baseChange E) =
      (LinearEquiv.conjAlgEquiv K L A).baseChange E := by
  rw [LinearEquiv.conjAlgEquiv_apply,LinearEquiv.conjAlgEquiv_apply,
    LinearMap.baseChange_comp,LinearMap.baseChange_comp]
  rfl

variable [Module.Finite K U] [Nontrivial U]

theorem change_lift_of (g : G) (i : X) (L : (Fin (n (π g i)) → K) ≃ₗ[K] (Fin (n i) → K))
    (h : ∀ A, S.f i (LinearEquiv.conjAlgEquiv K L A) = ρ.onEnd.act g (S.f (π g i) A)) :
    ∃ c : Eˣ, ∀ v, (S.change E).lift g i (Isotropic.e K E (n (π g i)) v) =
      (c : E) • Isotropic.e K E (n i) ((L.baseChange K E _ _) v) := by
  let e₁ := Isotropic.e K E (n (π g i))
  let e₂ := Isotropic.e K E (n i)
  let a := e₁.trans ((S.change E).lift g i)
  let b := (L.baseChange K E _ _).trans e₂
  have hne : Nontrivial (Fin (n (π g i)) → K) := by
    by_contra! hs
    have h0 : (1 : End K (Fin (n (π g i)) → K)) = 0 := LinearMap.ext fun _ => hs.elim _ _
    have hx := congrArg (S.f (π g i)) h0
    rw [map_one,map_zero] at hx
    exact one_ne_zero hx
  have he : (LinearEquiv.conjAlgEquiv E a).toAlgHom =
      (LinearEquiv.conjAlgEquiv E b).toAlgHom := by
    apply AlgHom.equalizer_eq_top.mp
    apply top_unique
    rw [← extended_end (K := K) (U := Fin (n (π g i)) → K) E]
    apply Algebra.adjoin_le
    rintro _ ⟨A,rfl⟩
    change LinearEquiv.conjAlgEquiv E ((S.change E).lift g i) (e₁.conj (A.baseChange E)) =
      e₂.conj (LinearEquiv.conjAlgEquiv E (L.baseChange K E _ _) (A.baseChange E))
    apply (S.change E).hi i
    unfold e₁ e₂
    rw [(S.change E).realizes,S.change_apply,base_conj,S.change_apply,h,change_onEnd]
  apply scalar a b
  intro x
  have h₁ := DFunLike.congr_fun he x
  exact h₁

theorem change_lift (g : G) (i : X) :
    ∃ c : Eˣ, ∀ v, (S.change E).lift g i (Isotropic.e K E (n (π g i)) v) =
      (c : E) • Isotropic.e K E (n i) (((S.lift g i).baseChange K E _ _) v) :=
  S.change_lift_of E g i _ (S.realizes g i)

end System
end GI.Vector.Coordinates.Decompose
