module

public import GITheory.LogSquared.Positions.MoveField

@[expose] public section

/-!
# Section degree over any algebraic extension of a finite field
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
namespace Descent
open GI.FiniteAlgebra Module
variable {K E G V : Type} [Group G] [Field K] [Field E] [Algebra K E]
    [AddCommGroup V] [Module E V] (ρ : LinearRight E G V)

variable (K) [Finite K] [Algebra.IsIntegral K E] [FiniteDimensional E V] [Finite G]
include K

theorem count (main : CFSG) {J : Type} [Fintype J] {T : J → Type}
    [∀ j, Group (T j)] [∀ j, Finite (T j)] [∀ j, IsSimpleGroup (T j)]
    [∀ j, Group.IsPerfect (T j)] (p : G →* ∀ j, T j) (hp : Surjective p)
    (hk : ρ.vectors.toPerm.ker ≤ p.ker) : Fintype.card J ≤ RankLayer.exponent * finrank E V := by
  let b := finBasis E V
  let L := field K ρ b
  have : Finite L := finite_field K ρ b
  have : FiniteDimensional L (form b L) := Module.Finite.of_basis (b.restrictScalars L)
  let h : Defined ρ b L := defined ρ b K
  rw [← dimension b L]
  exact (LayerCharge.linear (localAction ρ b L h) main p hp
    ((same_kernel ρ b L h).le.trans hk)).1

theorem alternating (main : CFSG) (u : G →* (V ≃ₗ[E] V)) (hu : Injective u)
    {a : ℕ} (ha : 5 ≤ a) (h : IsSection G (alternatingGroup (Fin a))) :
    a ≤ 9 * RankLayer.exponent * finrank E V := by
  have := Five.simple
  have := Five.perfect
  obtain ⟨M,p,hp⟩ := h.trans (IsSection.of_maps (Five.system a).product (Five.faithful a)
    (MonoidHom.id _) surjective_id)
  let v := u.comp M.subtype
  have hv : Injective v := hu.comp M.subtype_injective
  have hb := count K (right v) main (T := fun _ : Fin (a/5) => Five.Alt)
    p hp ((right_kernel v hv).le.trans bot_le)
  rw [Fintype.card_fin] at hb
  rw [mul_assoc]
  exact (by omega : a ≤ 9*(a/5)).trans (Nat.mul_le_mul_left 9 hb)

end Descent
end Movement

end GI.LogSquared.Positions
end

