module

public import GITheory.LogSquared.Models.Sizes

@[expose] public section

/-!
# An absolute polynomial order certificate for all small models
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

noncomputable def orderPower : ℕ := max (2*248^2) CFSG.Scale.factor

def Cheap (T : Type) [Group T] : Prop :=
  ∀ {d : ℕ}, EmbedsSym d T → Nat.card T ≤ d ^ orderPower

variable [Finite T] [Nontrivial T]

theorem bounded {q m : ℕ} (hm : m < 20)
    (ho : Nat.card T ≤ q ^ (m*m))
    (hq : ∀ {d : ℕ}, EmbedsSym d T → q ≤ d^4) : Cheap T := by
  intro d hd
  refine ho.trans ((Nat.pow_le_pow_left (hq hd) _).trans ?_)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by have := hd.two_le; omega)
  exact (Nat.mul_le_mul_left 4 (Nat.mul_le_mul hm.le hm.le)).trans
    ((by decide : 4*(20*20) ≤ 2*248^2).trans (le_max_left _ _))

theorem square_field {q d : ℕ} (hd : EmbedsSym d T) (h : q ≤ 2*d) : q ≤ d^4 :=
  (h.trans (double_degree hd)).trans (Nat.pow_le_pow_right (by have := hd.two_le; omega)
    (by decide))

theorem exceptional (he : Simple.ExceptionalModel T) : Cheap T := by
  intro d hd
  exact (he.bounded.order hd).trans
    (Nat.pow_le_pow_right (by have := hd.two_le; omega) (le_max_left _ _))

theorem sporadic (hs : CFSG.Sporadic T) : Cheap T := by
  intro d hd
  exact hs.order.trans (CFSG.Scale.order_le.trans
    ((Nat.pow_le_pow_left hd.two_le _).trans
      (Nat.pow_le_pow_right (by have := hd.two_le; omega) (le_max_right _ _))))

end GI.LogSquared.Models

