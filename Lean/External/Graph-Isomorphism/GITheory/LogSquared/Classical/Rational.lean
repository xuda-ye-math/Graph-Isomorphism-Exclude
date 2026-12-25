module

public import GITheory.LogSquared.Classical.Readout
public import GITheory.LogSquared.Classical.Cover
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Descent of separating coordinates to the ground field

Only the scalar used to detect a particular vector need be projected
back to the ground field. This avoids computing a splitting field or
comparing the ranks of two systems of equations.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module Submodule Natural

variable {G I E V Y : Type*} [Group G] [Field E] [AddCommGroup V] [Module E V]
    [AddCommGroup Y] [Module E Y] (ρ : G →* (V ≃ₗ[E] V)) (π : G → I → I)

/-- The equations used by the rational search, indexed by the marked tuple. -/
def fixed (i : I) : Submodule E (Dual E V) where
  carrier := {f | ∀ g, π g i = i → ∀ x, f (ρ g x) = f x}
  add_mem' := by
    intro a b ha hb g hg x
    simp only [LinearMap.add_apply,ha g hg x,hb g hg x]
  zero_mem' := by intro g hg x; rfl
  smul_mem' := by
    intro a b hb g hg x
    simp only [LinearMap.smul_apply,hb g hg x]

theorem fixed_span [FiniteDimensional E V] (R : I → V →ₗ[E] Y)
    (hi : Function.Injective (LinearMap.pi R))
    (he : ∀ g i x, R (π g i) (ρ g x) = R i x) :
    span E {f | ∃ i, f ∈ fixed ρ π i} = ⊤ := by
  apply Submodule.span_eq_top_of_ne_zero
  intro x hx
  obtain ⟨i,hn⟩ : ∃ i, R i x ≠ 0 := by
    by_contra! h
    apply hx
    apply hi
    funext i
    exact (h i).trans (map_zero (R i)).symm
  obtain ⟨ell,hell⟩ := Projective.exists_dual_ne_zero E hn
  refine ⟨ell.comp (R i),⟨i,?_⟩,hell⟩
  intro g hg v
  have e := he g i v
  rw [hg] at e
  exact congrArg ell e

theorem fixed_cover [Fintype I] {f : Dual E V} {i : I} (hf : f ∈ fixed ρ π i)
    (hπ : ∀ g h i, π g i = π h i → π (h⁻¹ * g) i = i) :
    Covered (fun g => f.comp (ρ g⁻¹).toLinearMap) (Fintype.card I) := by
  classical
  let pick (j : I) : G := if h : ∃ g, π g i = j then h.choose else 1
  apply (Covered.all (fun j => f.comp (ρ (pick j)⁻¹).toLinearMap)).pull id
  intro g
  have h : ∃ a, π a i = π g i := ⟨g,rfl⟩
  have eq : π (pick (π g i)) i = π g i := by
    unfold pick
    rw [dite_eq_left h]
    exact h.choose_spec
  refine ⟨π g i,?_⟩
  ext x
  have t := hf _ (hπ _ _ _ eq) (ρ (pick (π g i))⁻¹ x)
  rw [map_mul,mul_apply_eq_comp,← mul_apply_eq_comp (ρ (pick (π g i))),
    ← map_mul,mul_inv_cancel,map_one] at t
  exact t

end GI.LogSquared.Classical.Twist.Data
