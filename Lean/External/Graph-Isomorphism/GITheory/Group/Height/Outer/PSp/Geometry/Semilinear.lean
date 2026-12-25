module

public import GITheory.Group.Height.Outer.PSp.Geometry.Projectivity
public import GITheory.Group.Height.Outer.PSp.Recognize.Form

@[expose] public section

/-!
# Semilinearization of the symplectic directions

Nondegeneracy represents every linear form by the pairing with a vector.
Orthogonality preservation therefore supplies all transported hyperplanes.
The resulting semilinear equivalence has exactly the prescribed directions.
-/

namespace GI.Height.OuterBudget.Symp

open GI.Symplectic

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E] {ℓ : E →ₗ[F] F}

theorem planes_of_pair (hℓ : ℓ 1 = 1) (f : E × E → E × E)
    (h : ∀ x y, pair ℓ (f x) (f y) = 0 ↔ pair ℓ x y = 0) : Planes F f := by
  intro φ
  obtain ⟨v,hv⟩ := represents hℓ φ
  exact ⟨form ℓ (f v),fun x => (h v x).trans (by rw [hv x])⟩

theorem semilinearize [Finite F] (hℓ : ℓ 1 = 1) (hd : 3 ≤ Module.finrank F (E × E))
    (f : E × E → E × E) (h : ∀ x y, pair ℓ (f x) (f y) = 0 ↔ pair ℓ x y = 0) :
    ∃ σ : RingAut F, ∃ g : (E × E) ≃ₛₗ[(σ : F →+* F)] (E × E),
      (∀ x : E × E, Submodule.span F {f x} = Submodule.span F {g x}) ∧
      (∀ x y : E × E, pair ℓ (g x) (g y) = 0 ↔ pair ℓ x y = 0) := by
  let _ := Module.Finite.of_finite (R := F) (M := E × E)
  obtain ⟨σ,g,hg⟩ := (planes_of_pair hℓ f h).semilinear hd
  refine ⟨σ,g,fun x => ?_,fun x y => ?_⟩
  · obtain ⟨a,ha,he⟩ := hg x
    rw [he]
    exact (Submodule.span_singleton_eq_span_singleton.mpr ⟨Units.mk0 a ha,rfl⟩).symm
  · obtain ⟨a,ha,hx⟩ := hg x
    obtain ⟨b,hb,hy⟩ := hg y
    rw [← h x y,hx,hy,smul_pair,pair_smul,mul_eq_zero,or_iff_right ha,
      mul_eq_zero,or_iff_right hb]

end GI.Height.OuterBudget.Symp
