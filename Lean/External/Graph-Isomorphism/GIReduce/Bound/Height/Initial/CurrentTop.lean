module

public import GIReduce.Bound.Height.Initial.Count
public import GITheory.Bound.Pass.CurrentTop

@[expose] public section

/-!
# Current-top bounds without changing the trace

Use the rank estimate at the original size. This keeps the degree and
every edge of the trace fixed. Only the rank coefficient increases, at a
fixed additive cost in the exponent on the logarithmic parameter.
-/

namespace GI.Bound.CurrentTop

open GI.Tasks

set_option exponentiation.threshold 1024

variable {p : Monomial} {d N k l m : ℕ} {y : Label} {t : TaskTree}

theorem original_total {n : ℕ} (hn : n ≤ HeightScale.rankPower * Nat.log 2 N) :
    (n + 1) * increment p d N ≤ parameter d N ^ (HeightScale.logPower + exponent p) := by
  have hn' : n + 1 ≤ 2 ^ HeightScale.logPower * (2 ^ 63 * Nat.log 2 N + 1) := by
    rw [Nat.mul_add,← Nat.mul_assoc,← HeightScale.rankPower_eq,Nat.mul_one]
    exact Nat.add_le_add hn (Nat.pow_pos (by decide))
  calc
    _ ≤ 2 ^ HeightScale.logPower * (2 ^ 63 * Nat.log 2 N + 1) * increment p d N := Nat.mul_le_mul_right _ hn'
    _ ≤ _ := by
      rw [Nat.mul_assoc,Nat.pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (parameter_min _ _) HeightScale.logPower) (total_bound le_rfl)

theorem original_add_terminal (h : Trace p d N t.label k y l)
    (ht : Initial t (HeightScale.expand N)) :
    l + increment p d N ≤ k + parameter d N ^ (HeightScale.logPower + exponent p) := by
  have hx : credit t.label ≤ HeightScale.rankPower * Nat.log 2 N := by
    refine le_trans ?_ ht.original_rank
    unfold credit
    split <;> omega
  have h₁ := original_total (p := p) (d := d) hx
  rw [Nat.succ_mul] at h₁
  have h₂ := trace_bound h
  omega

theorem original_order_bound (h : Trace p d N t.label k y l)
    (ht : Initial t (HeightScale.expand N)) {M : ℕ} (terminal : m ≤ l + M) :
    m ≤ k + parameter d N ^ (HeightScale.logPower + exponent p) + M := by
  have he := original_add_terminal h ht
  omega

theorem original_index_bound (h : Trace p d N t.label 0 y l)
    (ht : Initial t (HeightScale.expand N)) {u : ℕ}
    (hu : u + 1 ≤ p.eval (Scales.mk d).P N)
    (terminal : m ≤ l + 64 * eta d * Nat.clog 2 (u + 1)) :
    m ≤ parameter d N ^ (HeightScale.logPower + exponent p) := by
  have he := original_add_terminal h ht
  have hl := increment_bound hu
  omega

end GI.Bound.CurrentTop
