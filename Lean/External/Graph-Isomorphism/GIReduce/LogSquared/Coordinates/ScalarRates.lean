module

public import GIReduce.LogSquared.Coordinates.NativeTableInput

@[expose] public section

/-!
# Polynomial overhead for pivots and scalar equations at every branch
-/

namespace GI.LogSquared.Coordinates


namespace ScalarRates
noncomputable def overhead (q : ℕ) := (q + (132+widthPower+4) + 30) + 2

theorem price {m n a b k : ℕ} (q : ℕ) (ha : 0 < a)
    (hb : b ≤ m^(132+widthPower+4)) (hk : k ≤ n) :
    a * (m+n+2)^q + b + (k+1)^30 ≤ a * (m+n+2)^(overhead q) := by
  let y := m+n+2
  have hy : 2 ≤ y := by unfold y; omega
  let l := q + (132+widthPower+4) + 30
  have h (i : ℕ) (hi : i ≤ l) : y^i ≤ a*y^l :=
    (Nat.pow_le_pow_right (by omega) hi).trans (Nat.le_mul_of_pos_left _ ha)
  have hq : a*y^q ≤ a*y^l :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by unfold l; omega))
  have h₁ : b ≤ a*y^l := hb.trans ((Nat.pow_le_pow_left
    (by unfold y; omega : m ≤ y) _).trans (h _ (by unfold l; omega)))
  have h₂ : (k+1)^30 ≤ a*y^l := (Nat.pow_le_pow_left (by unfold y; omega : k+1 ≤ y) _).trans
    (h _ (by unfold l; omega))
  change a*y^q + b + (k+1)^30 ≤ a*y^(l+2)
  rw [pow_add,← mul_assoc]
  exact (show a*y^q + b + (k+1)^30 ≤ a*y^l * 4 by omega).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy 2))
end ScalarRates
end GI.LogSquared.Coordinates

