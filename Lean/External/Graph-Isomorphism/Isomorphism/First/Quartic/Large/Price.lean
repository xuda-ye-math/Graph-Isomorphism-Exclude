module

public import GIMachine.Driver.Stack
public import GIReduce.Bound.Quartic.Window.Charge

@[expose] public section

/-!
# Local accounting for a compiled candidate dialogue

A rejected candidate pays for its own degree counter. Each proposal
test and loop continuation is charged to its incoming interval. The
price of the unframed execution is polynomial in the original local
charge, independently of the number of successive rejections.
-/

namespace GI.Quartic.Large

open GI.RAM.Driver

theorem degree_paid {d : ℕ} (b : ℕ) (x : Faithful.Input d) :
    x.degree + 1 ≤ (Window.solve b x).2 :=
  (Nat.le_succ _).trans ((Faithful.Window.Actual.degree_add_two x).trans
    (Faithful.Window.Actual.size_le Window.algorithm b x))

theorem interval_fee {F : ℕ} (hf : 8 ≤ F) (e : Entry) (n : ℕ) :
    n + F + 8 ≤ F * (e.ticks+n) := by
  have ht : 2 ≤ e.ticks := by cases e <;> simp [Entry.ticks]
  have hm := Nat.mul_le_mul_left F ht
  have hn := Nat.le_mul_of_pos_left n (by omega : 0 < F)
  rw [Nat.mul_add]
  omega

theorem raw_price {n m N A b C r : ℕ} (hN : 0 < N)
    (hm : m ≤ 5 + C * N^r * n) (hn : n ≤ A * N^b) :
    m ≤ (5 + C*A) * N^(r+b) := by
  rw [Nat.add_mul]
  apply hm.trans
  refine Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.pow_pos hN)) ?_
  rw [Nat.pow_add,Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul_left _ hn

end GI.Quartic.Large
