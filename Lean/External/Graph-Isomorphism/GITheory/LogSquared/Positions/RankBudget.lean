module

public import GITheory.LogSquared.Positions.RankJoint

@[expose] public section

/-!
# Integer form of the joint bounds used for movement
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace RankLayer
open Module

theorem square_exp (a : ℕ) : (a+1)^2 ≤ 4 * 2^a := by
  induction a with
  | zero => decide
  | succ a ih =>
    by_cases h : a < 2
    · interval_cases a <;> decide
    rw [pow_succ 2 a,← mul_assoc]
    exact le_trans (by nlinarith : (a+1+1)^2 ≤ (a+1)^2*2) (Nat.mul_le_mul_right 2 ih)

theorem square_absorb (a b : ℕ) (hb : 0 < b) :
    a^2 ≤ (b^2*4) * 2^(a/b) := by
  have h : a ≤ b*(a/b+1) := by
    rw [mul_add,mul_one]
    have := Nat.mod_add_div a b
    have := Nat.mod_lt a hb
    omega
  have h' := Nat.pow_le_pow_left h 2
  rw [mul_pow] at h'
  rw [mul_assoc]
  exact h'.trans (Nat.mul_le_mul_left _ (square_exp _))

theorem degree_absorb {a b L n : ℕ} (hb : 0 < b) (h : 2^a * L^b ≤ n^b) :
    a^2 * L ≤ b^2*4 * n := by
  have he : 2^(a/b) * L ≤ n := by
    apply (Nat.pow_le_pow_iff_left hb.ne').mp
    rw [mul_pow,← pow_mul]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.div_mul_le_self a b))).trans h
  refine (Nat.mul_le_mul_right _ (square_absorb a b hb)).trans ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ he

variable {I : Type} [Fintype I] {T : I → Type} [∀ i, Group (T i)]
    {n w : ℕ} (h : Profile T n exponent w)
include h

theorem count : Fintype.card I ≤ Nat.clog 2 n * exponent := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul]
  exact h.count.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)

theorem quadratic (i : I) :
    Fintype.card I ^ 2 * Nat.clog 2 (Simple.minIndex (T i)) ≤
      (2*exponent)^2*4 * (n*w) :=
  degree_absorb (Nat.mul_pos (by decide : 0 < 2) exp_pos) (h.degree i)

end RankLayer

open Module

theorem faithful_profile {E V H : Type} [Field E] [AddCommGroup V] [Module E V]
    [Finite E] [Finite V] [Group H] (main : CFSG) (f : H →* (V ≃ₗ[E] V))
    (hf : Injective f) (hi : Linear.Irreducible f) :
    ProfileBound H (finrank E V) RankLayer.exponent (RankLayer.scale * Nat.clog 2 (Nat.card E)) := by
  intro I _ T _ _ _ _ p hp
  exact ProfileBound.pull f hf (RankLayer.joint main hi.range) p hp

end GI.LogSquared.Positions
end

