module

public import GITheory.LogSquared.Dense.Flags

@[expose] public section

/-!
# A common pivot by cancellation along two flags
-/

set_option autoImplicit false
namespace GI.LogSquared.Dense
variable {X Y : Type} [AddCommGroup X] {b : ℕ}
variable [AddCommGroup Y] [Finite X] [Finite Y]
    (A : AddSubgroup (Fin b → X)) (B : AddSubgroup (Fin b → Y)) {z : ℕ}

theorem telescope (h : ∀ i, Nat.card (column A i) * Nat.card (row B i) ≤ z)
    (k : ℕ) (hk : k ≤ b) :
    Nat.card (before A k) * Nat.card B ≤ z^k * Nat.card (after B k) := by
  induction k with
  | zero =>
    rw [before,after,empty A _ (fun _ => Nat.zero_le _),whole B _ (fun _ => Nat.not_lt_zero _),
      AddSubgroup.card_bot,pow_zero]
  | succ k ih =>
    let i : Fin b := ⟨k,hk⟩
    calc
      _ ≤ (Nat.card (before A k) * Nat.card (column A i)) * Nat.card B :=
        Nat.mul_le_mul_right _ (column_step A i)
      _ = Nat.card (before A k) * Nat.card B * Nat.card (column A i) := by ac_rfl
      _ ≤ z^k * (Nat.card (after B (k+1)) * Nat.card (row B i)) * Nat.card (column A i) :=
        Nat.mul_le_mul_right _ ((ih (by omega)).trans (Nat.mul_le_mul_left _ (row_step B i)))
      _ = z^k * (Nat.card (column A i) * Nat.card (row B i)) * Nat.card (after B (k+1)) := by
        ac_rfl
      _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (h i))

theorem pivot (h : z^b < Nat.card A * Nat.card B) :
    ∃ i, z < Nat.card (column A i) * Nat.card (row B i) := by
  by_contra! hn
  have he := telescope A B hn b le_rfl
  rw [before,after,whole A _ (fun j => Nat.not_le.mpr j.isLt),empty B _ (fun j => j.isLt),
    AddSubgroup.card_bot,mul_one] at he
  exact h.not_ge he

end GI.LogSquared.Dense
