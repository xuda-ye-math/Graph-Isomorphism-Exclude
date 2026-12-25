module

public import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.Basic

@[expose] public section

/-!
# The ambient group on a relative matrix algebra

Both endpoints are normalized, hence so is their relative centralizer.
Innerness gives local linear lifts. Their projective product law and
scalar comparisons follow from equality of conjugation on all matrices.
-/

namespace GI.Vector.Coordinates.ChiefSection

open GI.FiniteAlgebra GI.ChiefStep Module

variable {F G V X : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup X] [Module F X] (ρ : LinearRight F G V)

theorem relative_normal {A B : Subalgebra F (End F V)}
    (ha : ρ.Normalizes A) (hb : ρ.Normalizes B) :
    ρ.Normalizes (B ⊓ Subalgebra.centralizer F (A : Set (End F V))) := by
  intro g t ht
  refine ⟨hb g t ht.1,(Subalgebra.mem_centralizer_iff F).mpr ?_⟩
  intro x hx
  have h := (Subalgebra.mem_centralizer_iff F).mp ht.2 _ (ha g⁻¹ x hx)
  have e := congrArg (ρ.onEnd.act g) h
  have hm (a b : End F V) : ρ.onEnd.act g (a*b) = ρ.onEnd.act g a * ρ.onEnd.act g b :=
    map_mul (LinearEquiv.conjAlgEquiv F (ρ.equiv g)) _ _
  rwa [hm,hm,show ρ.onEnd.act g (ρ.onEnd.act g⁻¹ x) = x from
    ρ.onEnd.vectors.inv_act _ _] at e

theorem ambient (f : End F X →ₐ[F] End F V) (hi : Function.Injective f)
    (hn : ρ.Normalizes f.range) :
    ∃ σ : ProjectiveRight F G X, ∀ g a, f ((σ.act g).conj a) = ρ.onEnd.act g (f a) := by
  have lift (g : G) : ∃ L : X ≃ₗ[F] X, ∀ a, f (L.conj a) = ρ.onEnd.act g (f a) := by
    let c := LinearEquiv.conjAlgEquiv F (ρ.equiv g)
    have he : (c.toAlgHom.comp f).range = f.range := by
      rw [AlgHom.range_comp]
      apply le_antisymm
      · rintro _ ⟨x,hx,rfl⟩
        exact hn g _ hx
      · intro x hx
        exact ⟨_,hn g⁻¹ _ hx,ρ.onEnd.vectors.inv_act _ _⟩
    exact Decompose.inner _ f (c.injective.comp hi) hi he
  choose L hL using lift
  refine ⟨⟨L,?_⟩,hL⟩
  intro g h
  apply Decompose.scalar (L (g*h)) ((L g).trans (L h))
  intro a
  apply hi
  change f ((L (g*h)).conj a) = f ((L h).conj ((L g).conj a))
  rw [hL,hL,hL,ρ.onEnd.act_mul]

variable (σ : ProjectiveRight F G X)

/-- Conjugation of a chosen lift agrees projectively with the lift of a conjugate. -/
theorem conjugate_lift (g u : G) :
    ∃ c : Fˣ, (σ.act g).conj (σ.act u).toLinearMap =
      (c : F) • (σ.act (g⁻¹*u*g)).toLinearMap := by
  obtain ⟨a,ha⟩ := σ.act_mul g (g⁻¹*u*g)
  obtain ⟨b,hb⟩ := σ.act_mul u g
  rw [← mul_assoc g, mul_inv_cancel_left] at ha
  refine ⟨b⁻¹*a,LinearMap.ext fun v => ?_⟩
  obtain ⟨x,rfl⟩ := (σ.act g).surjective v
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,LinearMap.smul_apply,
    Units.val_mul,mul_smul]
  change σ.act g (σ.act u x) = _ • ((a : F) • σ.act (g⁻¹*u*g) (σ.act g x))
  rw [← ha,hb,← mul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]

end GI.Vector.Coordinates.ChiefSection
