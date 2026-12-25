module

public import GITheory.Group.Height.Outer.PSp.Recognize.Form
public import Mathlib.Algebra.Ring.Aut

@[expose] public section

/-!
# The multiplier of a semilinear orthogonality map

For each nonzero vector the two associated functionals have the same
kernel. Their proportionality factors agree on nonorthogonal pairs.
A common nonorthogonal vector connects any two nonzero vectors.
-/

namespace GI.Height.OuterBudget.Symp

open GI.Symplectic
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {ℓ : E →ₗ[F] F}
variable {σ : RingAut F} {g : (E × E) ≃ₛₗ[(σ : F →+* F)] (E × E)}

theorem bridge (hℓ : ℓ 1 = 1) {v w : E × E} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ z : E × E, pair ℓ v z ≠ 0 ∧ pair ℓ w z ≠ 0 := by
  obtain ⟨x,hx⟩ := pair_nonzero hℓ hv
  obtain ⟨y,hy⟩ := pair_nonzero hℓ hw
  by_cases hwx : pair ℓ w x = 0
  · by_cases hvy : pair ℓ v y = 0
    · exact ⟨x+y,by simp [pair_add,hx,hy,hwx,hvy]⟩
    exact ⟨y,hvy,hy.symm ▸ one_ne_zero⟩
  exact ⟨x,hx.symm ▸ one_ne_zero,hwx⟩

theorem multiplier_at (hℓ : ℓ 1 = 1)
    (hg : ∀ x y, pair ℓ (g x) (g y) = 0 ↔ pair ℓ x y = 0)
    {v : E × E} (hv : v ≠ 0) : ∃ a : F, a ≠ 0 ∧
      ∀ y, pair ℓ (g v) (g y) = a * σ (pair ℓ v y) := by
  obtain ⟨z,hz⟩ := pair_nonzero hℓ hv
  refine ⟨pair ℓ (g v) (g z),fun h => one_ne_zero (hz.symm.trans ((hg _ _).mp h)),?_⟩
  intro y
  have h0 : pair ℓ v (y + (-pair ℓ v y) • z) = 0 := by
    rw [pair_add,pair_smul,hz,mul_one,add_neg_cancel]
  have h := (hg _ _).mpr h0
  rw [map_add,map_smulₛₗ,pair_add,pair_smul,map_neg,neg_mul,← sub_eq_add_neg,sub_eq_zero] at h
  exact h.trans (mul_comm _ _)

theorem factor_eq {v w : E × E} {a b : F}
    (hv : ∀ y, pair ℓ (g v) (g y) = a * σ (pair ℓ v y))
    (hw : ∀ y, pair ℓ (g w) (g y) = b * σ (pair ℓ w y))
    (h : pair ℓ v w ≠ 0) : a = b := by
  apply mul_right_cancel₀ ((map_ne_zero σ).mpr h)
  rw [← hv,pair_skew,hw,pair_skew ℓ w,map_neg,mul_neg,neg_neg]

theorem multiplier (hℓ : ℓ 1 = 1)
    (hg : ∀ x y, pair ℓ (g x) (g y) = 0 ↔ pair ℓ x y = 0) :
    ∃ a : F, a ≠ 0 ∧ ∀ x y, pair ℓ (g x) (g y) = a * σ (pair ℓ x y) := by
  have hu : (1,0) ≠ (0 : E × E) := by simp
  obtain ⟨a,ha,h⟩ := multiplier_at hℓ hg hu
  refine ⟨a,ha,?_⟩
  intro v y
  by_cases hv : v = 0
  · simp [hv,pair]
  obtain ⟨b,_,hb⟩ := multiplier_at hℓ hg hv
  obtain ⟨z,hz,hz'⟩ := bridge hℓ hu hv
  have hn : z ≠ 0 := fun h0 => hz (by rw [h0]; simp [pair])
  obtain ⟨c,_,hc⟩ := multiplier_at hℓ hg hn
  rw [hb,factor_eq h hc hz,factor_eq hb hc hz']

end GI.Height.OuterBudget.Symp
