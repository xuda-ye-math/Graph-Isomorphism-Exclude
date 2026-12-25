module

public import GIModel.Quartic
public import Isomorphism.GraphCost

@[expose] public section

/-!
# Accumulating the actual quartic request prices

The trace length bounds the number of fees. Local controller work
is added once. The general multiplier allows the concrete cross-graph
trace to use three even though the unrestricted plan allows twelve.
-/

namespace GI.Quartic.GraphCost

open GI.GraphCost

theorem fees {Q : Type*} (qs : List Q) (size : Q → ℕ) (C a b : ℕ) {n d R : ℕ}
    (count : qs.length ≤ R * n ^ 2)
    (width : ∀ q ∈ qs, size q ≤ 409600 * (n + 2) ^ 12) :
    (qs.map fun q => QuarticBudget C a b (size q) d).sum ≤
      QuarticBudget (R * C * 409602 ^ b) a (2 + 12 * b) n d := by
  let price := C * 2 ^ (a * d ^ 4) * (409602 * (n + 2) ^ 12) ^ b
  calc
    _ ≤ qs.length * price := Query.map_sum_le _ _ _ fun q hq =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (request_padding (width q hq)) b)
    _ ≤ (R * (n + 2) ^ 2) * price :=
      Nat.mul_le_mul_right _ (count.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) 2)))
    _ = _ := by
      unfold price QuarticBudget
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.pow_add]
      ring

theorem combined {Q : Type*} (qs : List Q) (size : Q → ℕ) (C a b : ℕ)
    {A k n d R work : ℕ} (localWork : work ≤ A * (n + 2) ^ k)
    (count : qs.length ≤ R * n ^ 2)
    (width : ∀ q ∈ qs, size q ≤ 409600 * (n + 2) ^ 12) :
    work + (qs.map fun q => QuarticBudget C a b (size q) d).sum ≤
      QuarticBudget (A + R * C * 409602 ^ b) a (combinedExponent k b) n d := by
  have total := fees (d := d) qs size C a b count width
  have pos : 1 ≤ n + 2 := by omega
  have base : 1 ≤ 2 ^ (a * d ^ 4) := Nat.one_le_pow _ _ (by decide)
  unfold QuarticBudget combinedExponent at *
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add
    (localWork.trans (Nat.mul_le_mul (Nat.le_mul_of_pos_right _ base)
      (Nat.pow_le_pow_right pos (le_max_left _ _))))
    (total.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_right _ _))))

end GI.Quartic.GraphCost
