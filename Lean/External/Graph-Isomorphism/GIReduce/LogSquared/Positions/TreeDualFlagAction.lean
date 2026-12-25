module

public import GIReduce.LogSquared.Positions.TreeDualFlagSplit

@[expose] public section

/-! # Diagonal action and the primary kernel of one split -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis
open Module Function
open scoped _root_.Classical
namespace Flag
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
open Submodule
variable (σ : G →* (V ≃ₗ[F] V)) {U C : Submodule F V} (hc : IsCompl U C)

variable (h : StableSpace σ U)

def split : G →* (V ≃ₗ[F] V) where
  toFun g := { diagonal σ hc g with
    invFun := diagonal σ hc g⁻¹
    left_inv := fun x => by
      change diagonal σ hc g⁻¹ (diagonal σ hc g x) = x
      rw [← diagonal_mul σ hc h,inv_mul_cancel,diagonal_one]
    right_inv := fun x => by
      change diagonal σ hc g (diagonal σ hc g⁻¹ x) = x
      rw [← diagonal_mul σ hc h,mul_inv_cancel,diagonal_one] }
  map_one' := LinearEquiv.ext (diagonal_one σ hc)
  map_mul' g k := LinearEquiv.ext (diagonal_mul σ hc h g k)

theorem apply_split (g : G) (x : V) :
    split σ hc h g x = σ g (U.projection C hc x) + C.projection U hc.symm (σ g x) := rfl

theorem left (g : G) {x : V} (hx : x ∈ U) : split σ hc h g x = σ g x := by
  rw [apply_split,projection_apply_of_mem_left hc hx,
    projection_apply_of_mem_right hc.symm (h g _ hx),add_zero]

theorem right : StableSpace (split σ hc h) C := by
  intro g x hx
  rw [apply_split,projection_apply_of_mem_right hc hx,map_zero,zero_add]
  exact projection_apply_mem _ _

theorem factors : σ.ker ≤ (split σ hc h).ker := by
  intro g hg
  change σ g = 1 at hg
  apply LinearEquiv.ext
  intro x
  rw [apply_split,hg]
  exact projection_add_projection_eq_self hc x

theorem primary {p : ℕ} [Fact p.Prime] [CharP F p]
    (g : G) (he : split σ hc h g = 1) : σ (g ^ p) = 1 := by
  rw [map_pow]
  apply GI.Linear.PrimePart.shear U
  · intro x hx
    rw [← left σ hc h g hx,he]
    rfl
  · intro x
    have w : split σ hc h g x - σ g x ∈ U := error_in σ hc h g x
    rw [he] at w
    change x - σ g x ∈ U at w
    rw [← neg_sub x]
    exact U.neg_mem w

end Flag
end GI.LogSquared.Positions.Mixed.Passive.DualAxis
end
