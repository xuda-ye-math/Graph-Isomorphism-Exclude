module

public import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.Span
public import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.Descent

@[expose] public section

/-!
# Factoring each subgroup operator

The local part of the factorization and the chosen ambient lift act
identically by conjugation on the relative centralizer. Their scalar
discrepancy can be absorbed into the lower algebra. This leaves one
operator for each element of the quotient as the spanning family.
-/

namespace GI.Vector.Coordinates.ChiefSection

open GI.FiniteAlgebra GI.ChiefStep Module

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {m n : ℕ} (ρ : LinearRight F G V) {L U : Subgroup G} [L.Normal]
    (f : End F (Fin n → F) →ₐ[F] End F V) (hi : Function.Injective f)
    (hr : f.range = algebra ρ U ⊓ Subalgebra.centralizer F (algebra ρ L : Set (End F V)))
    (σ : ProjectiveRight F G (Fin n → F))
    (hσ : ∀ g a, f ((σ.act g).conj a) = ρ.onEnd.act g (f a))

include hi hr hσ

omit [L.Normal] in
theorem lower_kernel : L ≤ σ.conjugation.left.ker := by
  intro g hg
  apply (in_kernel σ g).mpr
  intro x
  apply hi
  rw [hσ]
  exact (ρ.conjugate_fixed _ _).mpr (centralizes f hr _ (act_mem ρ hg) x)

variable [Module.Finite F V] (hA : End F (Fin m → F) ≃ₐ[F] algebra ρ L) (hLU : L ≤ U)

include hA hLU

theorem factor_lift (u : U) :
    ∃ a ∈ algebra ρ L, ρ.act u.val = a * f (σ.act u.val).toLinearMap := by
  let b : (algebra ρ U)ˣ := {
    val := ⟨_,act_mem ρ u.property⟩
    inv := ⟨_,act_mem ρ (U.inv_mem u.property)⟩
    val_inv := Subtype.ext (by
      change ρ.act u.val * ρ.act u.val⁻¹ = 1
      rw [← ρ.act_mul_op,inv_mul_cancel,ρ.act_one_op])
    inv_val := Subtype.ext (by
      change ρ.act u.val⁻¹ * ρ.act u.val = 1
      rw [← ρ.act_mul_op,mul_inv_cancel,ρ.act_one_op]) }
  obtain ⟨a,B,hB⟩ := Decompose.factor hA (algebra_le ρ hLU) f hi hr b
    (fun x hx => normalizes ρ L u.val x hx)
  change ρ.act u.val = a.val.val * f B.toLinearMap at hB
  have intertwine (x : End F (Fin n → F)) :
      f (B.conj x) * ρ.act u.val = ρ.act u.val * f x := by
    have he : B.conj x * B.toLinearMap = B.toLinearMap * x := by
      apply LinearMap.ext
      intro v
      change B (x (B.symm (B v))) = B (x v)
      rw [B.symm_apply_apply]
    rw [hB,← mul_assoc,← (centralizes f hr _ a.val.property _).eq,mul_assoc,mul_assoc,
      ← map_mul,he,map_mul]
  have hc : ∀ x, LinearEquiv.conjAlgEquiv F B x =
      LinearEquiv.conjAlgEquiv F (σ.act u.val) x := by
    intro x
    apply hi
    change f (B.conj x) = f ((σ.act u.val).conj x)
    rw [hσ]
    apply LinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := (ρ.bijective u.val).surjective v
    change (f (B.conj x) * ρ.act u.val) w =
      ρ.act u.val (f x (ρ.act u.val⁻¹ (ρ.act u.val w)))
    rw [intertwine,show ρ.act u.val⁻¹ (ρ.act u.val w) = w from ρ.vectors.act_inv w _]
    rfl
  obtain ⟨c,hc'⟩ := Decompose.scalar B (σ.act u.val) hc
  have hmap : B.toLinearMap = (c : F) • (σ.act u.val).toLinearMap := LinearMap.ext hc'
  refine ⟨(c : F) • a.val.val,(algebra ρ L).smul_mem a.val.property _,?_⟩
  rw [hB,hmap,map_smul,Algebra.mul_smul_comm,Algebra.smul_mul_assoc]

theorem quotient_span [Nontrivial V] (τ : ProjectiveRight F (sectionGroup L U) (Fin n → F))
    (ha : ∀ u : U, ∃ c : Fˣ, ∀ x, τ.act (project L U u) x = (c : F) • σ.act u.val x) :
    Submodule.span F (Set.range fun t => (τ.act t).toLinearMap) = ⊤ := by
  have h (u : U) : ∃ a ∈ algebra ρ L, ρ.act u.val = a * f (τ.act (project L U u)).toLinearMap := by
    obtain ⟨a,h₁,h₂⟩ := factor_lift ρ f hi hr σ hσ hA hLU u
    obtain ⟨c,hc⟩ := ha u
    have hg : (τ.act (project L U u)).toLinearMap =
        (c : F) • (σ.act u.val).toLinearMap := LinearMap.ext hc
    refine ⟨(↑c⁻¹ : F) • a,(algebra ρ L).smul_mem h₁ _,?_⟩
    rw [h₂,hg,map_smul,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,
      ← mul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]
  have he := factor_span hA (algebra_le ρ hLU) f hi hr _ _ (span ρ U) h
  apply top_unique
  rw [← he]
  exact Submodule.span_mono (by rintro _ ⟨u,rfl⟩; exact ⟨project L U u,rfl⟩)

end GI.Vector.Coordinates.ChiefSection
