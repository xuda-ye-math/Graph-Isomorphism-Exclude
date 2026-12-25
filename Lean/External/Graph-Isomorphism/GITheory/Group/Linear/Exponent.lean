module

public import GITheory.Group.Linear.AutomorphismOrder
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# A uniform polynomial cost for the class-two part

For positive d ≤ m², the elementary automorphism estimate
d^(1 + floor(log₂ d)) costs at most 2^(9m).
-/

namespace GI.Linear

private theorem log_cost (k : ℕ) : (2 * (k+1))^2 ≤ 9 * 2^k := by
  by_cases h : k < 2
  · interval_cases k <;> decide
  have hk : 2 ≤ k := by omega
  clear h
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2]
    nlinarith

theorem quotient_cost {d m : ℕ} (hd : 0 < d) (hle : d ≤ m^2) :
    d^(Nat.log 2 d + 1) ≤ 2^(m*9) := by
  let k := Nat.log 2 m
  have hm : m ≠ 0 := by intro he; rw [he] at hle; simp at hle; omega
  have hpow : 2^k ≤ m := Nat.pow_log_le_self _ hm
  have hu : m < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hd' : d < 2^(2*(k+1)) := by
    rw [mul_comm 2, pow_mul,pow_two]
    rw [pow_two] at hle
    exact hle.trans_lt (Nat.mul_lt_mul_of_lt_of_lt hu hu)
  have hl : Nat.log 2 d + 1 ≤ 2*(k+1) := Nat.log_lt_of_lt_pow hd.ne' hd'
  refine (Nat.pow_le_pow_left hd'.le _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.mul_le_mul_left _ hl).trans ?_
  rw [← pow_two,mul_comm m]
  exact (log_cost k).trans (Nat.mul_le_mul_left _ hpow)

namespace Core

variable {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    {H : Subgroup (V ≃ₗ[K] V)} {A E : Subgroup H} [A.Normal]
    (h : Core A E) (hp : Primitive H)

include h hp

theorem automorphism_cost : Nat.card (MulAut E) ≤ (Nat.card V)^10 := by
  have := h.abelian
  have ht := quotient_cost Nat.card_pos (h.degree hp)
  have hn : 2^(Module.finrank K V * 9) ≤ (Nat.card V)^9 := by
    rw [Module.natCard_eq_pow_finrank (K := K),← pow_mul]
    exact Nat.pow_le_pow_left Finite.one_lt_card _
  exact h.automorphisms hp |>.trans ((Nat.mul_le_mul (Scalar.card A hp).le (ht.trans hn)).trans
    (pow_succ' (Nat.card V) 9).symm.le)

end Core
end GI.Linear
