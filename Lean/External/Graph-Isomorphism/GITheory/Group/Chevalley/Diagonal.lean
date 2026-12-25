module

public import GITheory.Group.Chevalley.Cover

@[expose] public section

/-!
# Diagonal root groups and noncentrality

If a second copy commutes with the first, a commutator in their
diagonal can vanish only if the corresponding commutator in the
first copy commutes with the whole first copy. A single coordinate
of the long-root matrices detects the obstruction over every field.
-/

namespace GI.Chevalley

variable {F G : Type*} [Field F] [Group G]

def Witness (r : Root F G) (y : G) : Prop :=
  ∀ a, a ≠ 0 → ¬ Commute ((y * r.x a)⁻¹ * (r.x a * y)) (r.x 1)

theorem Witness.opposed {r : Root F G} {y : G} (h : Witness r y)
    (a : F) (ha : a ≠ 0) : ¬ Commute (r.x a) y := by
  intro he
  apply h a ha
  rw [he.eq,inv_mul_cancel]
  exact Commute.one_left _

theorem Witness.diagonal {r : Root F G} {y : G} (h : Witness r y)
    (t : F → G) (z : G)
    (xx : ∀ a b, Commute (r.x a) (t b))
    (xz : ∀ a, Commute (r.x a) z)
    (ty : ∀ a, Commute (t a) y)
    (a : F) (ha : a ≠ 0) : ¬ Commute (r.x a * t a) (y * z) := by
  intro he
  have he' := he.eq
  rw [(ty a).mul_mul_mul_comm,(xz a).symm.mul_mul_mul_comm] at he'
  have hr : (y*r.x a)⁻¹*(r.x a*y) = z*t a*(t a*z)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul,← mul_assoc,eq_mul_inv_iff_mul_eq]
    exact he'
  apply h a ha
  rw [hr]
  exact ((xz 1).symm.mul_left (xx 1 a).symm).mul_left
    (((xx 1 a).symm.mul_left (xz 1).symm).inv_left)

variable {Z : Type*} [AddCommGroup Z] [Module F Z] (ℓ : Z →ₗ[F] F)
  (W : Type*) [AddCommGroup W] [Module F W]

theorem upper_inv (a : F) : (upper ℓ W a)⁻¹ = upper ℓ W (-a) := by
  rw [inv_eq_iff_mul_eq_one,← upper_add,add_neg_cancel,upper_zero]

theorem lower_inv (a : F) : (lower ℓ W a)⁻¹ = lower ℓ W (-a) := by
  rw [inv_eq_iff_mul_eq_one]
  apply LinearEquiv.ext
  intro x
  change lower ℓ W a (lower ℓ W (-a) x) = x
  simp only [lower_apply]
  refine Prod.ext (Prod.ext (Prod.ext rfl ?_) ?_) (Prod.ext rfl (Prod.ext rfl ?_))
  · ring
  · ring
  · dsimp; rw [neg_smul,neg_add_cancel_right]

theorem root_witness : Witness (root ℓ W) (lower ℓ W 1) := by
  intro a ha he
  have hh := congrArg (fun g : Space F Z W ≃ₗ[F] Space F Z W =>
    (g (((1,0),0),0,0,0)).1.2) he.eq
  simp only [root,mul_inv_rev,upper_inv,lower_inv,mul_apply_eq_comp,upper_apply,
    lower_apply,step,map_zero] at hh
  have ht : a^2 = 0 := by linear_combination -hh
  exact (pow_ne_zero 2 ha) ht

variable {E : Type*} [Field E]

theorem Witness.map {r : Root F G} {y : G} (h : Witness r y)
    {H : Type*} [Group H] (j : G →* H) (hj : Function.Injective j) :
    Witness (r.map j hj) (j y) := by
  intro a ha he
  apply h a ha
  apply hj
  simp only [map_mul,map_inv]
  exact he.eq

theorem Witness.restrict {r : Root F G} {y : G} (h : Witness r y)
    (ι : E →+* F) : Witness (r.restrict ι) y := by
  intro a ha he
  apply h (ι a) ((map_ne_zero ι).mpr ha)
  simpa only [Root.restrict,map_one] using he

end GI.Chevalley
