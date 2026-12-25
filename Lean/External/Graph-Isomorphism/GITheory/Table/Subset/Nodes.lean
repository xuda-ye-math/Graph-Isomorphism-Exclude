module

public import GITheory.Table.Subset.Weight
public import GITheory.Bound.Cost.Scale

@[expose] public section

/-!
# Counting the leaves of the subset recursion

There is one call for each ordered pair of half-size rows, and one
additional call on the completed table. With binary rounding the
resulting product is at most 2^(15n+6), including the empty domain.
-/

namespace GI.Tables.Subset

variable {X : Type*} [DecidableEq X] (xs : List X)

def nodes : ℕ → ℕ
  | 0 => 1
  | m+1 => ((choices xs (2^m)).length^2 + 1) * nodes m

theorem overhead (m j : ℕ) :
    (((choices xs (2^m)).length^2 + 1 : ℕ) : ℝ) ≤
      2^(1 + 2*(j+1)*2^m) * (1 + 1/(2:ℝ)^(j+1))^(2*xs.length) := by
  have h1 : (1:ℝ) ≤ 2^(j+1) := one_le_pow₀ (by norm_num)
  let a := (2:ℝ)^(j+1)
  let b := 1 + 1/a
  have h2 : 1 ≤ b := le_add_of_nonneg_right (by unfold a; positivity)
  have h : ((choices xs (2^m)).length : ℝ)^2 ≤ (a^(2^m)*b^xs.length)^2 :=
    pow_le_pow_left₀ (by positivity) (weighted xs _ h1) _
  have hu : 1 ≤ (a^(2^m)*b^xs.length)^2 :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ h2))
  push_cast
  refine (add_le_add h hu).trans_eq ?_
  rw [← two_mul,mul_pow,← pow_mul,← pow_mul,pow_add,pow_one]
  unfold b a
  rw [← pow_mul,show (j+1)*(2^m*2) = 2*(j+1)*2^m by ring, mul_comm xs.length 2]
  exact (mul_assoc _ _ _).symm

theorem nodes_le (m j : ℕ) :
    (nodes xs m : ℝ) ≤ 2^(m + 2*(j+2)*2^m) * reserve j ^ (2*xs.length) := by
  induction m generalizing j with
  | zero =>
    rw [nodes,Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (reserve_ge _))
  | succ m ih =>
    rw [nodes,Nat.cast_mul]
    have h := mul_le_mul (overhead xs m j) (ih (j+1)) (by positivity) (by positivity)
    refine h.trans ?_
    rw [mul_mul_mul_comm,← pow_add,← mul_pow]
    have he : 1 + 2*(j+1)*2^m + (m + 2*(j+1+2)*2^m) = m+1 + 2*(j+2)*2^(m+1) := by ring
    rw [he]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply pow_le_pow_left₀ _ (reserve_step _)
    unfold reserve
    positivity

theorem nodes_binary :
    nodes xs (Nat.clog 2 xs.length) ≤ 2^(15*xs.length + 6) := by
  let n := xs.length
  let m := Nat.clog 2 n
  have hm : m ≤ n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  have hp : 2^m ≤ 2*n+1 := by
    by_cases h : 1 < n
    · exact (Binary.pow_clog_le h).trans (Nat.le_succ _)
    · have he : m ≤ 0 := Nat.clog_le_of_le_pow (by rw [pow_zero]; omega)
      rw [Nat.eq_zero_of_le_zero he,pow_zero]
      omega
  have h := nodes_le xs m 1
  rw [reserve_one,← pow_add] at h
  have ht : nodes xs m ≤ 2^(m + 2*(1+2)*2^m + 2*n) := by exact_mod_cast h
  exact ht.trans (Nat.pow_le_pow_right (by decide) (by unfold n at *; omega))

end GI.Tables.Subset
