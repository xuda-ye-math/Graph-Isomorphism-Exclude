module

public import GITheory.Table.Fixed.Count
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Recurrence for the charged fixed-series dialogue

N bounds the packet, the local operation price and the three budgets
of one nonabelian merge. Each stage is allowed N^33 for setup and the
same per parent pair. The higher stages are charged once on the parent
matrix and once per target label on the recursive matrices.
-/

namespace GI.Tables.Fixed

theorem coefficient_positive (l : List ℕ) : 0 < coefficient l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons f l ih =>
    rw [coefficient]
    exact lt_of_lt_of_le ih (Nat.le_add_right _ _)

def charge (N n depth c : ℕ) := n ^ 2 * ((depth + 1) * c * N ^ 34)

theorem charge_mono {N n m depth c : ℕ} (h : m ≤ n) :
    charge N m depth c ≤ charge N n depth c :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)

theorem charge_start {N n : ℕ} (hn : 1 ≤ n) : N ^ 34 ≤ charge N n 0 1 := by
  rw [charge, Nat.one_mul]
  exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hn)

theorem charge_stage {N n m c : ℕ} (f depth : ℕ) (hN : 2 ≤ N) (hn : 1 ≤ n)
    (hm : m ≤ n) (hc : 1 ≤ c) :
    N ^ 33 + (m ^ 2 * (N ^ 33 + f * charge N f depth c) + charge N m depth c) ≤
      charge N n (depth + 1) (c + f ^ 3 * c) := by
  have hc' : 1 ≤ c + f ^ 3 * c := le_trans hc (Nat.le_add_right _ _)
  have h : N ^ 33 * 2 ≤ (c + f ^ 3 * c) * N ^ 34 := by
    apply le_trans (Nat.mul_le_mul_left _ hN)
    rw [← Nat.pow_succ]
    exact Nat.le_mul_of_pos_left _ hc'
  calc
    _ ≤ n ^ 2 * N ^ 33 +
        (n ^ 2 * (N ^ 33 + f * charge N f depth c) + charge N n depth c) :=
      Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.pow_pos hn))
        (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm _)) (charge_mono hm))
    _ = n ^ 2 * (N ^ 33 * 2 + (depth + 1) * (c + f ^ 3 * c) * N ^ 34) := by
      unfold charge
      ring
    _ ≤ n ^ 2 * ((c + f ^ 3 * c) * N ^ 34 +
        (depth + 1) * (c + f ^ 3 * c) * N ^ 34) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right h _)
    _ = _ := by
      rw [charge, Nat.succ_mul, Nat.add_mul]
      ring

end GI.Tables.Fixed
