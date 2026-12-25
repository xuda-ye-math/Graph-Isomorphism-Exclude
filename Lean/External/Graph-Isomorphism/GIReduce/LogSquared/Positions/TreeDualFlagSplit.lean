module

public import GIReduce.LogSquared.Positions.TreeDualGrade

@[expose] public section

/-! # Splitting off a stable subspace on the original vector space -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis
open Module Function
open scoped _root_.Classical
namespace Flag
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
open Submodule
variable (σ : G →* (V ≃ₗ[F] V)) {U C : Submodule F V} (hc : IsCompl U C)

def diagonal (g : G) : V →ₗ[F] V :=
  (σ g).toLinearMap.comp (U.projection C hc) +
    (C.projection U hc.symm).comp (σ g).toLinearMap

theorem diagonal_apply (g : G) (x : V) :
    diagonal σ hc g x = σ g (U.projection C hc x) + C.projection U hc.symm (σ g x) := rfl

theorem diagonal_one (x : V) : diagonal σ hc 1 x = x := by
  rw [diagonal_apply,map_one]
  exact projection_add_projection_eq_self hc x

variable (h : StableSpace σ U)
include h

theorem diagonal_fst (g : G) (x : V) :
    U.projection C hc (diagonal σ hc g x) = σ g (U.projection C hc x) := by
  rw [diagonal_apply,map_add,projection_apply_of_mem_left hc
    (h g _ (projection_apply_mem hc x)),projection_apply_of_mem_right hc
      (projection_apply_mem hc.symm _),add_zero]

theorem diagonal_snd (g : G) (x : V) :
    C.projection U hc.symm (diagonal σ hc g x) = C.projection U hc.symm (σ g x) := by
  rw [diagonal_apply,map_add,projection_apply_of_mem_right hc.symm
    (h g _ (projection_apply_mem hc x)),projection_apply_of_mem_left hc.symm
      (projection_apply_mem hc.symm _),zero_add]

theorem error_in (g : G) (x : V) : diagonal σ hc g x - σ g x ∈ U := by
  rw [← projection_apply_eq_zero_iff hc.symm,map_sub,diagonal_snd σ hc h,sub_self]

theorem diagonal_mul (g k : G) (x : V) :
    diagonal σ hc (g*k) x = diagonal σ hc g (diagonal σ hc k x) := by
  have eq := h g _ (error_in σ hc h k x)
  rw [map_sub,← projection_apply_eq_zero_iff hc.symm,map_sub,sub_eq_zero] at eq
  rw [diagonal_apply,diagonal_apply σ hc g,diagonal_fst σ hc h,eq,map_mul]
  rfl

end Flag
end GI.LogSquared.Positions.Mixed.Passive.DualAxis
end
