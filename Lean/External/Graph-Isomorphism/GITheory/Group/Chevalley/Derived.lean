module

public import GITheory.Group.Chevalley.Cover

@[expose] public section

/-!
# Root matrices inside the derived subgroup

When a nonidentity square is available, the diagonal torus writes
every positive and negative root element as a single commutator.
Both calculations take place over the root field.
-/

namespace GI.Chevalley

open scoped commutatorElement
variable {F E G : Type*} [Field F] [Field E] [Group G]

theorem additive_commutator {K : Subgroup G} (x : F → G)
    (hx : ∀ a, x a ∈ K) (ha : ∀ a b, x (a+b) = x a * x b)
    {c : F} (hc : c ≠ 1) {t : G} (ht : t ∈ K) (hs : ∀ a, t * x a = x (c*a) * t)
    (a : F) : x a ∈ ⁅K,K⁆ := by
  let b := a / (c-1)
  have he : ⁅t,x b⁆ = x a := by
    rw [commutatorElement_def,hs,mul_inv_cancel_right,mul_inv_eq_iff_eq_mul,← ha]
    congr 1
    rw [← sub_eq_iff_eq_add,← sub_one_mul]
    exact mul_div_cancel₀ _ (sub_ne_zero.mpr hc)
  exact he ▸ Subgroup.commutator_mem_commutator ht (hx b)

variable {Z : Type*} [AddCommGroup Z] [Module E Z] (ℓ : Z →ₗ[E] E)
    (W : Type*) [AddCommGroup W] [Module E W]

theorem lower_add (a b : E) : lower ℓ W (a+b) = lower ℓ W a * lower ℓ W b := by
  apply LinearEquiv.ext
  intro x
  simp only [mul_apply_eq_comp,lower_apply]
  refine Prod.ext (Prod.ext (Prod.ext rfl ?_) ?_) (Prod.ext rfl (Prod.ext rfl ?_))
  · ring
  · ring
  · dsimp; rw [add_smul,add_comm (a • _),add_assoc]

theorem torus_lower (c : Eˣ) (a : E) :
    torus ℓ W c⁻¹ * lower ℓ W a = lower ℓ W ((c:E)^2 * a) * torus ℓ W c⁻¹ := by
  apply LinearEquiv.ext
  intro x
  simp only [mul_apply_eq_comp,torus_apply,lower_apply,Units.val_inv_eq_inv_val,inv_inv]
  refine Prod.ext (Prod.ext (Prod.ext rfl ?_) ?_) (Prod.ext rfl (Prod.ext rfl ?_))
  · dsimp; field_simp
  · dsimp; field_simp
  · dsimp
    rw [smul_add,smul_smul,smul_smul]
    congr 2
    field_simp

variable {W} (ι : F →+* E) (j : (Space E Z W ≃ₗ[E] Space E Z W) →* G)
  {K : Subgroup G} [Finite F]

theorem derived (hf : 4 ≤ Nat.card F) (hx : ∀ a, j (upper ℓ W (ι a)) ∈ K)
    (hy : ∀ a, j (lower ℓ W (ι a)) ∈ K) :
    (∀ a, j (upper ℓ W (ι a)) ∈ ⁅K,K⁆) ∧ (∀ a, j (lower ℓ W (ι a)) ∈ ⁅K,K⁆) := by
  obtain ⟨c,hc⟩ := Root.sq_ne hf
  have ht := torus_mem ℓ ι j hx hy
  constructor
  · apply additive_commutator _ hx _ hc (ht c)
    · intro a
      rw [← map_mul,← map_mul,torus_upper,map_mul ι,map_pow]
      rfl
    · intro a b; rw [map_add,upper_add,map_mul]
  · have hl := ht c⁻¹
    rw [map_inv] at hl
    apply additive_commutator _ hy _ hc hl
    · intro a
      rw [← map_mul,← map_mul,torus_lower,map_mul ι,map_pow]
      rfl
    · intro a b; rw [map_add,lower_add,map_mul]

end GI.Chevalley
