module

public import GIReduce.LogSquared.Tables.Corner

@[expose] public section

/-!
# The two costs of the simultaneous fixer
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Residual
open GI.Tables GI.LogSquared.Models GI.LogSquared.Dense Matrix
open scoped MatrixGroups

variable {F : Type} [Field F] {m k n B E r : ℕ}

variable [Finite F]

theorem corner_capacity (hk : k ≤ m) :
    Nat.card F^(k*k) ≤ Nat.card F^m * Nat.card SL(k,F) := by
  have ht := Nat.card_le_card_of_injective _ (Polar.middle_inj (F := F) (k := k))
  rw [Nat.card_prod,Polar.triangle_count,← sq,← pow_mul,mul_comm _ 2] at ht
  rw [Polar.triangular, pow_add,mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right Nat.card_pos hk) ht

theorem corner_count [DecidableEq F] (P : Block F m k) :
    Nat.card (fixed (paired F m) (markers (complementMatrix P))).group ≤ Nat.card F^(k*k) := by
  let S := (fixed (paired F m) (markers (complementMatrix P))).group
  have h (g : S) := (markers_iff _ g.val).mp g.property
  have hu := Nat.card_le_card_of_injective (fun x : S => corner P x.val.val)
    (fun x y he => Subtype.ext (Subtype.ext (corner_unique P (h x) (h y) he)))
  rw [Matrix.card_matrix,Nat.card_fin] at hu
  exact hu

theorem corner_budget {t : ℕ} (hk : k ≤ m) (hv : Nat.card F^m ≤ n) (ht : t ≤ n)
    (hr : 40008 ≤ r)
    (hc : Nat.card F^(m*m) ≤ Nat.card F^(k*k) * (Nat.card F^m)^Linear.baseLoss * t^Linear.indexLoss) :
    Nat.card SL(m,F) ≤ n^r * Nat.card SL(k,F) := by
  have hu := Nat.card_le_card_of_injective (fun x : SL(m,F) => x.val)
    (fun _ _ h => Subtype.ext h)
  rw [Matrix.card_matrix,Nat.card_fin] at hu
  have hn := lt_of_lt_of_le (pow_pos Nat.card_pos _) hv
  apply (hu.trans hc).trans
  calc
    _ ≤ n * Nat.card SL(k,F) * n^Linear.baseLoss * n^Linear.indexLoss :=
      Nat.mul_le_mul (Nat.mul_le_mul ((corner_capacity hk).trans (Nat.mul_le_mul_right _ hv))
        (Nat.pow_le_pow_left hv _)) (Nat.pow_le_pow_left ht _)
    _ = n^(1 + Linear.baseLoss + Linear.indexLoss) * Nat.card SL(k,F) := by
      rw [pow_add,pow_add,pow_one]
      rw [mul_right_comm n (Nat.card SL(k,F)),mul_right_comm _ (Nat.card SL(k,F))]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hn
      ((by decide : 1 + Linear.baseLoss + Linear.indexLoss ≤ 40008).trans hr))

end GI.LogSquared.Star.Residual
