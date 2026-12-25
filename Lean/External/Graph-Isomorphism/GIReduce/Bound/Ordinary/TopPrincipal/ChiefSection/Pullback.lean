module

public import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.LiftSpan

@[expose] public section

/-!
# Pullback of a projective action to a split factor

When a matrix algebra embedding has range equal to the algebra of
lifts, every lift and its inverse have unique preimages. This gives
exact equality on the chosen representatives, retaining the scalar
kernel and giving a spanning family on the new matrix space.
-/

namespace GI.Vector.Coordinates.ChiefSection

open GI.FiniteAlgebra Module

variable {F T X Y : Type} [Field F] [Group T] [AddCommGroup X] [Module F X]
    [AddCommGroup Y] [Module F Y] (τ : ProjectiveRight F T X)

theorem inverse_mem (t : T) : (τ.act t).symm.toLinearMap ∈ lifts τ := by
  obtain ⟨a,ha⟩ := (in_kernel_iff τ 1).mp τ.conjugation.left.ker.one_mem
  obtain ⟨b,hb⟩ := τ.act_mul t t⁻¹
  rw [mul_inv_cancel] at hb
  have he : (τ.act t).symm.toLinearMap = ((a⁻¹*b : Fˣ) : F) • (τ.act t⁻¹).toLinearMap := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := (τ.act t).surjective y
    change (τ.act t).symm (τ.act t x) = ((a⁻¹*b : Fˣ) : F) • τ.act t⁻¹ (τ.act t x)
    rw [LinearEquiv.symm_apply_apply,Units.val_mul,mul_smul,← hb,ha,
      ← mul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]
  rw [he]
  exact (lifts τ).smul_mem (lift_mem τ _) _

theorem degree_ge [Nontrivial T] [Module.Finite F X]
    (hf : ∀ t, (∃ c : Fˣ, ∀ x, τ.act t x = (c : F) • x) → t = 1) :
    2 ≤ finrank F X := by
  obtain ⟨t,ht⟩ := exists_ne (1 : T)
  by_contra h
  apply ht
  apply hf t
  by_cases hs : Subsingleton X
  · exact ⟨1,fun _ => hs.elim _ _⟩
  have : Nontrivial X := not_subsingleton_iff_nontrivial.mp hs
  have hp := finrank_pos (R := F) (M := X)
  have hd : finrank F (End F X) = 1 := by
    rw [finrank_linearMap,show finrank F X = 1 by omega,one_mul]
  apply (in_kernel_iff τ t).mp
  apply (in_kernel τ t).mpr
  intro a
  obtain ⟨c,rfl⟩ := (finrank_eq_one_iff_of_ne_zero' (1 : End F X) one_ne_zero).mp hd a
  change LinearEquiv.conjAlgEquiv F (τ.act t) (c • 1) = _
  rw [map_smul,map_one]

variable (f : End F Y →ₐ[F] End F X) (hi : Function.Injective f) (hr : f.range = lifts τ)

include hi hr

theorem pull_equiv (t : T) : ∃ L : Y ≃ₗ[F] Y, f L.toLinearMap = (τ.act t).toLinearMap := by
  have hx : (τ.act t).toLinearMap ∈ f.range := hr.symm ▸ lift_mem τ t
  have hy : (τ.act t).symm.toLinearMap ∈ f.range := hr.symm ▸ inverse_mem τ t
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  change f x = (τ.act t).toLinearMap at hx
  change f y = (τ.act t).symm.toLinearMap at hy
  have hxy : x * y = 1 := by
    apply hi
    rw [map_mul,hx,hy,map_one]
    exact LinearMap.ext (τ.act t).apply_symm_apply
  have hyx : y * x = 1 := by
    apply hi
    rw [map_mul,hy,hx,map_one]
    exact LinearMap.ext (τ.act t).symm_apply_apply
  exact ⟨LinearEquiv.ofLinearMap x y hxy hyx,hx⟩

theorem pull_action : ∃ δ : ProjectiveRight F T Y, ∀ t,
    f (δ.act t).toLinearMap = (τ.act t).toLinearMap := by
  choose L hL using pull_equiv τ f hi hr
  refine ⟨⟨L,?_⟩,hL⟩
  intro t u
  obtain ⟨c,hc⟩ := product_lift τ t u
  have h : (L (t*u)).toLinearMap = (c : F) • ((L u).toLinearMap * (L t).toLinearMap) := by
    apply hi
    rw [hL,hc,map_smul,map_mul,hL,hL]
  exact ⟨c,LinearMap.congr_fun h⟩

variable (δ : ProjectiveRight F T Y)
    (hδ : ∀ t, f (δ.act t).toLinearMap = (τ.act t).toLinearMap)

include hδ

theorem pull_full : Submodule.span F (Set.range fun t => (δ.act t).toLinearMap) = ⊤ := by
  have hle : f.range ≤ (lifts δ).map f := by
    rw [hr]
    apply Algebra.adjoin_le
    rintro _ ⟨t,rfl⟩
    exact ⟨_,lift_mem δ t,hδ t⟩
  rw [← lift_span]
  apply top_unique
  intro A _
  obtain ⟨B,hB,h⟩ := hle (show f A ∈ f.range from ⟨A,rfl⟩)
  rw [← hi h]
  exact hB

omit hi hr in
theorem pull_faithful
    (hf : ∀ t, (∃ c : Fˣ, ∀ x, τ.act t x = (c : F) • x) → t = 1)
    (t : T) (ht : ∃ c : Fˣ, ∀ y, δ.act t y = (c : F) • y) : t = 1 := by
  obtain ⟨c,hc⟩ := ht
  have he : (δ.act t).toLinearMap = (c : F) • (1 : End F Y) := LinearMap.ext hc
  have h : (τ.act t).toLinearMap = (c : F) • (1 : End F X) := by
    rw [← hδ,he,map_smul,map_one]
  exact hf t ⟨c,LinearMap.congr_fun h⟩

end GI.Vector.Coordinates.ChiefSection
