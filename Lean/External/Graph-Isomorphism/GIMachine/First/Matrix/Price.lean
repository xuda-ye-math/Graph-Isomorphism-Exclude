module

public import GIMachine.First.Matrix.Actual
public import GIMachine.First.Request.Restore

@[expose] public section

/-!
# Collecting all costs of the first-table preamble

Only the two sweeps increase the polynomial degree of the compiled
cell cost. All other visible work is of degree at most fourteen.
-/

namespace GI.RAM.First.Actual

open Request

variable {p x m a b z N e C c : ℕ}

theorem scaled (hN : 0 < N) (ht : p+x+1 ≤ N) (hm : m+1 ≤ N)
    {r : ℕ} (hr : r+1 ≤ e) : (p+x+1)^r*(m+1) ≤ N^e := by
  apply le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left ht r) hm)
  rw [← Nat.pow_succ]
  exact Nat.pow_le_pow_right hN hr

theorem point_bound (ht : p+x+1 ≤ N) (hm : m+1 ≤ N) (hb : b ≤ N)
    (he : 3 ≤ e) (hc : c ≤ C*N^e) :
    point p x m b c ≤ (C+1620)*N^e := by
  have hs := scaled (by omega) ht hm he
  have hn := Nat.le_self_pow (by omega : e ≠ 0) N
  rw [point,effortStart,Nat.mul_assoc 1500,Nat.add_mul]
  omega

theorem vector_bound (hx : x ≤ N) (hN : 0 < N) (hc : c ≤ C*N^e) :
    Matrix.vectorFee x c ≤ (C+47)*N^(e+1) := by
  have hs := Nat.mul_le_mul hc hx
  rw [Nat.mul_assoc,← Nat.pow_succ,Nat.succ_eq_add_one] at hs
  have hn := Nat.le_self_pow (by omega : e+1 ≠ 0) N
  rw [Matrix.vectorFee,WindowInput.Pair.fee,Nat.add_mul c,Nat.add_mul C]
  omega

theorem prepare_bound (ht : p+x+1 ≤ N) (hm : m+1 ≤ N) (ha : a ≤ N) (hb : b ≤ N)
    (he : 5 ≤ e) : Request.effort p x m a b ≤ 1865*N^e := by
  have hs := scaled (by omega) ht hm he
  have hn := Nat.le_self_pow (by omega : e ≠ 0) N
  rw [Request.effort,Nat.mul_assoc 1800]
  omega

theorem finish_bound (ht : p+x+1 ≤ N) (hm : m+1 ≤ N) (ha : a ≤ N) (hb : b ≤ N)
    (hz : z ≤ N^14) (he : 14 ≤ e) : finishCost p x m a b z ≤ 234*N^e := by
  have hs := scaled (by omega) ht hm (by omega : 2+1 ≤ e)
  have hn := Nat.le_self_pow (by omega : e ≠ 0) N
  have hy := hz.trans (Nat.pow_le_pow_right (by omega) he)
  rw [finishCost,Nat.mul_assoc 200]
  omega

def total (p x m a b z c : ℕ) :=
  1 + Request.effort p x m a b +
    (1 + Matrix.effort x (point p x m b c) + finishCost p x m a b z)

theorem total_bound (ht : p+x+1 ≤ N) (hm : m+1 ≤ N) (ha : a ≤ N) (hb : b ≤ N)
    (hz : z ≤ N^14) (he : 14 ≤ e) (hc : c ≤ C*N^e) :
    total p x m a b z c ≤ (C+3815)*N^(e+2) := by
  have hp := point_bound ht hm hb (by omega) hc
  have hv := vector_bound (by omega : x ≤ N) (by omega) hp
  have hg := vector_bound (by omega : x ≤ N) (by omega) hv
  have hs := prepare_bound ht hm ha hb (by omega : 5 ≤ e+2)
  have hf := finish_bound ht hm ha hb hz (by omega : 14 ≤ e+2)
  have hn := Nat.le_self_pow (by omega : e+2 ≠ 0) N
  rw [show e+1+1=e+2 by omega] at hg
  simp only [Nat.add_mul] at hg
  rw [total,Matrix.effort,Nat.add_mul C]
  omega

end GI.RAM.First.Actual
