module

public import GITheory.Group.Height.Outer.PSU.Levi.Chart

@[expose] public section

/-!
# The normalized action of the line stabilizer

Divide the action on the perpendicular quotient by the scalar on
the first coordinate. This kills scalar maps. The kernel then acts
on the affine chart by translations.
-/

namespace GI.Height.OuterBudget.Unitary.Levi

noncomputable section

variable {F ι : Type*} [Field F] [StarRing F] [Fintype ι]

def motion (g : parabolic ι F) : (ι → F) →ₗ[F] (ι → F) :=
  (front g.val)⁻¹ • middle g.val

theorem motion_apply (g : parabolic ι F) (x : ι → F) :
    motion g x = (front g.val)⁻¹ • (g.val.val (mid x)).2.1 := rfl

theorem motion_one (x : ι → F) : motion (1 : parabolic ι F) x = x := by
  change (1 : F)⁻¹ • x = x
  simp

theorem motion_mul (g h : parabolic ι F) (x : ι → F) :
    motion (g*h) x = motion g (motion h x) := by
  change (front (g.val*h.val))⁻¹ • middle (g.val*h.val) x =
    (front g.val)⁻¹ • middle g.val ((front h.val)⁻¹ • middle h.val x)
  rw [front_mul g.property, middle_mul g.property h.property, map_smul, smul_smul, mul_inv]

def representation : parabolic ι F →* ((ι → F) ≃ₗ[F] (ι → F)) where
  toFun g :=
    { motion g with
      invFun := motion g⁻¹
      left_inv := fun x => by
        change motion g⁻¹ (motion g x) = x
        rw [← motion_mul, inv_mul_cancel, motion_one]
      right_inv := fun x => by
        change motion g (motion g⁻¹ x) = x
        rw [← motion_mul, mul_inv_cancel, motion_one] }
  map_one' := LinearEquiv.ext motion_one
  map_mul' g h := LinearEquiv.ext (motion_mul g h)

theorem representation_apply (g : parabolic ι F) (x : ι → F) :
    representation g x = (front g.val)⁻¹ • (g.val.val (mid x)).2.1 := rfl

theorem scalar_kernel (g : parabolic ι F) (c : F) (hc : c ≠ 0)
    (he : ∀ v, g.val.val v = c • v) : representation g = 1 := by
  ext x
  rw [representation_apply, front, he, he]
  simp [f, mid, hc]

theorem scaled_middle {g : parabolic ι F} (hg : representation g = 1) (x : ι → F) :
    middle g.val x = front g.val • x := by
  have hx : (front g.val)⁻¹ • middle g.val x = x :=
    DFunLike.congr_fun hg x
  exact (inv_smul_eq_iff₀ (front_ne g.property)).mp hx

theorem norm_one [Nonempty ι] {g : parabolic ι F} (hg : representation g = 1) :
    star (front g.val) * front g.val = 1 := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  let x : ι → F := Pi.single i 1
  have hx : B x x = 1 := by simp [B, x, Pi.single_apply]
  have h := B_middle g.property x x
  rw [scaled_middle hg, smul_B, B_smul, hx, mul_one] at h
  exact h

theorem back_eq_front [Nonempty ι] {g : parabolic ι F} (hg : representation g = 1) :
    back g.val = front g.val := by
  apply star_injective
  exact mul_right_cancel₀ (front_ne g.property) ((dual g.property).trans (norm_one hg).symm)

end
end GI.Height.OuterBudget.Unitary.Levi
