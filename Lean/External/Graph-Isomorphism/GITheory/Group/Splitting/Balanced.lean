module

public import GITheory.Group.Splitting.Chain
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# A short set whose pointwise stabilizer has no large orbit

Prescribing all letters individually and prescribing only their set give
incompatible estimates if the stabilizer chain is too long.
-/

namespace GI.Splitting

open Equiv

theorem factorial_lower (m : ℕ) : m^m ≤ 3^m * m.factorial := by
  have h := Real.pow_div_factorial_le_exp (m : ℝ) (by positivity) m
  have he : Real.exp (m : ℝ) ≤ 3^m := by
    rw [← mul_one (m : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have := (div_le_iff₀ (by positivity : (0 : ℝ) < m.factorial)).mp (h.trans he)
  exact_mod_cast this

theorem length_le {n m r k : ℕ} (hn : 0 < n) (hr : 0 < r)
    (h : n^m * r ≤ 2^m * (n.choose m * (k^m*r))) : m ≤ 6*k := by
  have hc : n^m ≤ n.choose m * (2*k)^m := by
    apply Nat.le_of_mul_le_mul_right _ hr
    rw [mul_pow]
    exact h.trans_eq (by ring)
  have hf : m.factorial ≤ (2*k)^m := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hn m)
    calc
      n^m * m.factorial ≤ (n.choose m * (2*k)^m) * m.factorial := Nat.mul_le_mul_right _ hc
      _ = n.descFactorial m * (2*k)^m := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow n m)
  by_cases hm : m = 0
  · omega
  apply (Nat.pow_le_pow_iff_left hm).mp
  have hl := (factorial_lower m).trans (Nat.mul_le_mul_left _ hf)
  rw [← mul_pow, ← mul_assoc] at hl
  exact hl

theorem exists_balanced {X : Type*} [Fintype X] [Nontrivial X] (H : Subgroup (Perm X))
    {n : ℕ} (h : Limited n H) :
    ∃ s : Finset X, s.card ≤ 6 * scale n ∧ Balanced H s := by
  by_contra! hh
  have hn := Fintype.one_lt_card (α := X)
  let m := 6 * scale n + 1
  obtain ⟨s,hs,hc⟩ := chain H hn m (fun t ht => hh t (Nat.le_of_lt_succ ht))
  have hp := prescribed H s h
  rw [hs] at hp
  have hu := length_le (Nat.zero_lt_of_lt hn) Nat.card_pos
    (hc.trans (Nat.mul_le_mul_left _ hp))
  exact (Nat.lt_succ_self _).not_ge hu

end GI.Splitting
