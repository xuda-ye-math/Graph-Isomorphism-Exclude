module

public import GITheory.Group.Height.Outer.PSp.Field.Multiplier
public import GITheory.Group.Height.Outer.PSL2.Abelian

@[expose] public section

/-!
# Products of symplectic semilinear maps in opposite orders

Finite-field automorphisms commute and act trivially on square classes.
The two product multipliers therefore differ by a square. Correcting that
scalar identifies the two actions by an element of the symplectic group.
-/

namespace GI.Height.OuterBudget.Symp

open GI.Symplectic
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {ℓ : E →ₗ[F] F}

theorem lift_isometry (hℓ : ℓ 1 = 1) (f : E × E ≃ E × E)
    (h : ∀ x y, pair ℓ (f x) (f y) = pair ℓ x y) :
    ∃ a : Sp ℓ, ∀ v, a.val v = f v := by
  have ext (u v : E × E) (he : ∀ x, pair ℓ u (f x) = pair ℓ v (f x)) : u = v := by
    apply sub_eq_zero.mp
    apply (form_nondeg hℓ).1
    intro y
    obtain ⟨x,rfl⟩ := f.surjective y
    rw [map_sub,LinearMap.sub_apply,form_apply,form_apply,he,sub_self]
  have hl : IsLinearMap F (f : E × E → E × E) := by
    constructor
    · intro x y
      apply ext
      intro z
      rw [h,add_pair,add_pair,h,h]
    intro c x
    apply ext
    intro z
    rw [h,smul_pair,smul_pair,h]
  exact ⟨⟨f.toLinearEquiv hl,h⟩,fun _ => rfl⟩

variable [Finite F] {σ τ : RingAut F}
variable {g : (E × E) ≃ₛₗ[(σ : F →+* F)] (E × E)}
variable {h : (E × E) ≃ₛₗ[(τ : F →+* F)] (E × E)}

theorem swap_square {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (σ τ : RingAut F) :
    ∃ r : F, r ≠ 0 ∧ r^2 * (a * σ b) = b * τ a := by
  have hs : IsSquare (b * τ a / (a * σ b)) := by
    convert (RankTwo.field_square τ ha).div (RankTwo.field_square σ hb) using 1
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  obtain ⟨r,hr⟩ := hs
  have he : r^2 * (a * σ b) = b * τ a := by
    rw [pow_two,← hr,div_mul_cancel₀ _ (mul_ne_zero ha ((map_ne_zero σ).mpr hb))]
  refine ⟨r,?_,he⟩
  rintro rfl
  exact mul_ne_zero hb ((map_ne_zero τ).mpr ha) (by simpa using he.symm)

theorem swap_pair (hℓ : ℓ 1 = 1)
    (hg : ∀ x y, pair ℓ (g x) (g y) = 0 ↔ pair ℓ x y = 0)
    (hh : ∀ x y, pair ℓ (h x) (h y) = 0 ↔ pair ℓ x y = 0) :
    ∃ r : F, r ≠ 0 ∧ ∀ x y,
      pair ℓ (r • g (h x)) (r • g (h y)) = pair ℓ (h (g x)) (h (g y)) := by
  obtain ⟨a,ha,hg'⟩ := multiplier hℓ hg
  obtain ⟨b,hb,hh'⟩ := multiplier hℓ hh
  obtain ⟨r,hr,he⟩ := swap_square ha hb σ τ
  refine ⟨r,hr,?_⟩
  intro x y
  rw [smul_pair,pair_smul,hg',hh',hh',hg',map_mul,map_mul,
    ← RingAut.mul_apply,RankTwo.field_commute σ τ,RingAut.mul_apply]
  calc
    _ = r^2 * (a * σ b) * τ (σ (pair ℓ x y)) := by ring
    _ = _ := by rw [he,mul_assoc]

theorem swap_isometry (hℓ : ℓ 1 = 1)
    (hg : ∀ x y, pair ℓ (g x) (g y) = 0 ↔ pair ℓ x y = 0)
    (hh : ∀ x y, pair ℓ (h x) (h y) = 0 ↔ pair ℓ x y = 0) :
    ∃ (a : Sp ℓ) (r : F), ∀ v, a.val (h (g v)) = r • g (h v) := by
  obtain ⟨r,hr,he⟩ := swap_pair hℓ hg hh
  let A := g.toEquiv.trans h.toEquiv
  let B := h.toEquiv.trans g.toEquiv
  let f := A.symm.trans (B.trans (LinearEquiv.smulOfNeZero F (E × E) r hr).toEquiv)
  have hf (v : E × E) : f (A v) = r • g (h v) := by
    rw [show f (A v) = (B.trans (LinearEquiv.smulOfNeZero F (E × E) r hr).toEquiv)
      (A.symm (A v)) from rfl,A.symm_apply_apply]
    rfl
  have hi (x y : E × E) : pair ℓ (f x) (f y) = pair ℓ x y := by
    obtain ⟨u,rfl⟩ := A.surjective x
    obtain ⟨v,rfl⟩ := A.surjective y
    rw [hf,hf]
    exact he u v
  obtain ⟨a,ha⟩ := lift_isometry hℓ f hi
  exact ⟨a,r,fun v => (ha (A v)).trans (hf v)⟩

end GI.Height.OuterBudget.Symp
