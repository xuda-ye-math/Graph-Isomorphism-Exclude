module

public import GITheory.Table.Subset.Choices
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A simultaneous bound for all subset levels

The count at quota k is at most M^k times (1 + 1/M)^n for every
M at least one. Doubling M on descent pays for the smaller quotas.
The inflation factors telescope against 1 + 2/M.
-/

namespace GI.Tables.Subset

variable {X : Type*} [DecidableEq X]

theorem weighted (xs : List X) (k : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    ((choices xs k).length : ℝ) ≤ M^k * (1 + 1/M)^xs.length := by
  have hp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  induction xs generalizing k with
  | nil =>
    simp only [choices,List.length_singleton,Nat.cast_one,List.length_nil,pow_zero,mul_one]
    exact one_le_pow₀ hM
  | cons x xs ih =>
    cases k with
    | zero =>
      simp only [choices,List.length_singleton,Nat.cast_one,pow_zero,one_mul]
      exact one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    | succ k =>
      rw [choices,List.length_append,List.length_map,Nat.cast_add,List.length_cons]
      refine (add_le_add (ih (k+1)) (ih k)).trans_eq ?_
      rw [pow_succ,pow_succ]
      field_simp

noncomputable def reserve (j : ℕ) : ℝ := 1 + 2/2^j

theorem reserve_one : reserve 1 = 2 := by norm_num [reserve]

theorem reserve_ge (j : ℕ) : 1 ≤ reserve j := by
  unfold reserve
  exact le_add_of_nonneg_right (by positivity)

theorem reserve_step (j : ℕ) : (1 + 1/(2:ℝ)^(j+1)) * reserve (j+1) ≤ reserve j := by
  have h : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  unfold reserve
  rw [pow_succ]
  field_simp
  linarith

end GI.Tables.Subset
