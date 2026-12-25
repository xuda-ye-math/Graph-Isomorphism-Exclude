module

public import GIReduce.Query.Bounds
public import GITheory.Bound.Cost.Scale
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Composition of the local graph work and all string requests

The constants from the graph reduction are explicit. The exponents of
the caller and service may differ. All constants remain outside the
quantification over graphs.
-/

namespace GI.GraphCost

def combinedC (A C b : Nat) := A + 12 * C * 409602 ^ b

def combinedExponent (k b : Nat) := max k (2 + 12 * b)

theorem request_padding {n w : Nat} (hw : w ≤ 409600 * (n + 2) ^ 12) :
    w + 2 ≤ 409602 * (n + 2) ^ 12 := by
  have h : 1 ≤ (n + 2) ^ 12 := Nat.one_le_pow _ _ (by omega)
  omega

theorem fee_sum_le {Q : Type*} (l : List Q) (size : Q → Nat) (C a b n d : Nat)
    (hn : l.length ≤ 12 * n ^ 2) (hw : ∀ q ∈ l, size q ≤ 409600 * (n + 2) ^ 12) :
    (l.map fun q => Budget C a b (size q) d).sum ≤
      Budget (12 * C * 409602 ^ b) a (2 + 12 * b) n d := by
  let B := C * 2 ^ (a * d * loglogUp d) * (409602 * (n + 2) ^ 12) ^ b
  calc
    _ ≤ l.length * B := Query.map_sum_le _ _ _ fun q hq =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (request_padding (hw q hq)) b)
    _ ≤ (12 * (n + 2) ^ 2) * B :=
      Nat.mul_le_mul_right _ (hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)))
    _ = _ := by
      unfold B Budget
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.pow_add]
      ring

theorem combined {Q : Type*} (l : List Q) (size : Q → Nat) (A k C a b n d localWork : Nat)
    (hl : localWork ≤ A * (n + 2) ^ k) (hn : l.length ≤ 12 * n ^ 2)
    (hw : ∀ q ∈ l, size q ≤ 409600 * (n + 2) ^ 12) :
    localWork + (l.map fun q => Budget C a b (size q) d).sum ≤
      Budget (combinedC A C b) a (combinedExponent k b) n d := by
  have h := fee_sum_le l size C a b n d hn hw
  have hbase : 1 ≤ n + 2 := by omega
  have hf : 1 ≤ 2 ^ (a * d * loglogUp d) := Nat.one_le_pow _ _ (by decide)
  unfold Budget combinedC combinedExponent at *
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add
    (hl.trans (Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hf)
      (Nat.pow_le_pow_right hbase (le_max_left _ _))))
    (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hbase (le_max_right _ _))))

end GI.GraphCost
