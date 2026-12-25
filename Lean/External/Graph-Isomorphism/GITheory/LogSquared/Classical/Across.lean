module

public import GITheory.LogSquared.Classical.Extend

@[expose] public section

/-!
# Extending genuine actions to all copies

Equality can be tested on the images of the intertwiners. There the
group law is already known. The same test verifies compatibility with
each operator from the index group and its commutant.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module

variable {U Z K V W : Type*} [AddCommGroup U] [AddCommGroup Z] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (D : Data U Z K) (A : U → (V ≃ₗ[K] V)) (B : U → (W ≃ₗ[K] W))
    [Fintype U] [Nontrivial V]
    (ha : D.Acts A) (hb : D.Acts B) (hc : (Fintype.card U : K) ≠ 0)

include ha hb hc

theorem detect_values (R S : End K W)
    (he : ∀ T : V →ₗ[K] W, Intertwines A B T → ∀ x, R (T x) = S (T x)) (y : W) :
    R y = S y := DFunLike.congr_fun (D.detect_maps A B ha hb hc R S he) y

theorem extend_commutes (R : End K V) (S : End K W) (hs : Extends A B R S)
    (C : End K W) (hC : ∀ z x, C (B z x) = B z (C x)) (y : W) :
    S (C y) = C (S y) := by
  refine D.detect_values A B ha hb hc (S.comp C) (C.comp S) ?_ y
  intro T ht x
  have hct : Intertwines A B (C.comp T) := by
    intro z u
    simp only [LinearMap.comp_apply,ht z,hC]
  exact (hs (C.comp T) hct x).trans (congrArg C (hs T ht x).symm)

theorem extend_implements (R : V ≃ₗ[K] V) (S : W ≃ₗ[K] W)
    (hs : Extends A B R.toLinearMap S.toLinearMap) (e : U ≃+ U) (hr : Implements A e R) :
    Implements B e S := by
  intro z y
  refine D.detect_values A B ha hb hc (S.toLinearMap.comp (B z).toLinearMap)
    ((B (e z)).toLinearMap.comp S.toLinearMap) ?_ y
  intro T ht x
  simp only [LinearMap.comp_apply,← ht z,hs T ht,LinearEquiv.coe_coe,hr z,ht (e z)]

variable [IsAlgClosed K] [FiniteDimensional K V] {G : Type*} [Group G]

theorem across (hs : Simple A) (ρ : G →* (V ≃ₗ[K] V)) :
    ∃ σ : G →* (W ≃ₗ[K] W), ∀ g, Extends A B (ρ g).toLinearMap (σ g).toLinearMap := by
  choose S hS using fun g => D.extension A B ha hs hc (ρ g).toLinearMap
  have h1 : S 1 = LinearMap.id := by
    apply D.detect_maps A B ha hb hc
    intro T ht x
    rw [hS 1 T ht,map_one]
    rfl
  have hm (g h : G) : S (g*h) = (S g).comp (S h) := by
    apply D.detect_maps A B ha hb hc
    intro T ht x
    rw [LinearMap.comp_apply,hS h T ht,hS g T ht,hS (g*h) T ht,map_mul]
    rfl
  have hi (g : G) : Function.LeftInverse (S g⁻¹) (S g) := by
    intro y
    rw [← LinearMap.comp_apply,← hm,inv_mul_cancel,h1]
    rfl
  let E (g : G) : W ≃ₗ[K] W :=
    { S g with
      invFun := S g⁻¹
      left_inv := hi g
      right_inv := fun y => by
        change S g (S g⁻¹ y) = y
        simpa only [inv_inv] using hi g⁻¹ y }
  refine ⟨⟨⟨E,?_⟩,?_⟩,fun g => hS g⟩
  · exact LinearEquiv.ext fun y => DFunLike.congr_fun h1 y
  · exact fun g h => LinearEquiv.ext fun y => DFunLike.congr_fun (hm g h) y

end GI.LogSquared.Classical.Twist.Data
