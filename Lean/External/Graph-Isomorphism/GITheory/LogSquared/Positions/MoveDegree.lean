module

public import GITheory.LogSquared.Positions.MoveKernels
public import GITheory.LogSquared.Positions.PrimitiveKernel

@[expose] public section

/-!
# Alternating sections of arbitrary finite matrix groups
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
open GI.FiniteAlgebra Module

variable {E V G : Type} [Field E] [AddCommGroup V] [Module E V] [Group G]

def right (u : G →* (V ≃ₗ[E] V)) : LinearRight E G V where
  act g := (u g⁻¹).toLinearMap
  act_one x := by simp
  act_mul g h x := by simp [mul_inv_rev]

theorem right_kernel (u : G →* (V ≃ₗ[E] V)) (hu : Injective u) :
    (right u).vectors.toPerm.ker = ⊥ := by
  apply bot_unique
  intro g hg
  have h : u g⁻¹ = 1 := LinearEquiv.ext fun v => (Test.ker_iff _ g).mp hg v
  exact mem_bot.mpr (inv_eq_one.mp (hu (h.trans (map_one u).symm)))

variable [Finite E] [FiniteDimensional E V]

theorem section_count (main : CFSG) {I : Type} [Fintype I] {S : I → Type}
    [∀ i, Group (S i)] [∀ i, Finite (S i)] [∀ i, IsSimpleGroup (S i)]
    [∀ i, Group.IsPerfect (S i)] (h : IsSection (V ≃ₗ[E] V) (∀ i, S i)) :
    Fintype.card I ≤ RankLayer.exponent * finrank E V := by
  obtain ⟨K,p,hp⟩ := h
  exact (LayerCharge.linear (right K.subtype) main p hp
    ((right_kernel K.subtype K.subtype_injective).le.trans bot_le)).1

theorem letter_degree (main : CFSG) {a : ℕ} (ha : 5 ≤ a)
    (h : IsSection (V ≃ₗ[E] V) (alternatingGroup (Fin a))) :
    a ≤ 9 * RankLayer.exponent * finrank E V := by
  have := Five.simple
  have := Five.perfect
  have he := h.trans (IsSection.of_maps (Five.system a).product (Five.faithful a)
    (MonoidHom.id _) surjective_id)
  have hb := section_count (S := fun _ : Fin (a/5) => Five.Alt) main he
  rw [Fintype.card_fin] at hb
  rw [mul_assoc]
  exact (by omega : a ≤ 9*(a/5)).trans (Nat.mul_le_mul_left 9 hb)

end Movement

end GI.LogSquared.Positions
end

