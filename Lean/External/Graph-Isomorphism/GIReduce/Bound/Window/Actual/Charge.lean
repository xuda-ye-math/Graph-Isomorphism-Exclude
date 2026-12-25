module

public import GIReduce.Bound.Window.Direct

@[expose] public section

/-!
# Paying for conversion from the observed window cost

The reserve covers the actual packet lengths and the compiler setup
even when the string solver returns much faster than its worst case.
These inequalities hold for every degree and every direct solver.
-/

namespace GI.Faithful.Window.Actual

open GI.Tables

variable {d : ℕ} (L : Solver) (e : ℕ) (x : Input d)

private theorem scan_ge {B : ℕ} (h : 0 < B) (e : ℕ) :
    B ≤ SmallWork.scan B e := by
  have hr : 0 < Bounded.reserve B (B^3) := by
    unfold Bounded.reserve Bounded.scan
    positivity
  unfold SmallWork.scan
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.pow_pos h))
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ hr)
  exact (Nat.le_self_pow (by decide : 2 ≠ 0) B).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem local_power : (task x).size ^ 12 ≤ localWork e x :=
  scan_ge (Nat.pow_pos ((by decide : 0 < 16).trans_le (task x).small)) e

theorem power_le : (task x).size ^ 12 ≤ (Window.apply L e x).2 :=
  (local_power e x).trans (Nat.le_add_left _ _)

theorem size_le : (task x).size ≤ (Window.apply L e x).2 :=
  (Nat.le_self_pow (by decide : 12 ≠ 0) _).trans (power_le L e x)

theorem setup_le :
    (task x).setup + (L.run (task x)).2 ≤ (Window.apply L e x).2 := by
  rw [Nat.add_comm]
  have hs : 0 < (task x).size := (by decide : 0 < 16).trans_le (task x).small
  exact Nat.add_le_add_left ((setup_bound x).trans
    ((Nat.pow_le_pow_right hs (by decide : 9 ≤ 12)).trans (local_power e x))) _

theorem degree_add_two : x.degree + 2 ≤ (task x).size := by
  have h := Nat.le_self_pow (by decide : 2 ≠ 0) x.degree
  rw [sq] at h
  change x.degree + 2 ≤ 16 + x.degree*x.degree
  omega

theorem io_le (hc : L.Correct) :
    x.payload.encode.length + (x.encodeReply (Window.apply L e x).1).length ≤
      (Window.apply L e x).2 := by
  have hi : x.payload.encode.length ≤ (x.degree + 2) ^ 5 :=
    (Nat.le_add_left _ _).trans (x.compressed_size x.compact)
  have ho := x.reply_size _ (Window.correct L e x hc)
  have hs : 2 ≤ (task x).size := (by decide : 2 ≤ 16).trans (task x).small
  have hm := Nat.pow_le_pow_left (degree_add_two x) 5
  exact (Size.add hs (hi.trans hm) (ho.trans hm)).trans
    (Size.up hs le_rfl (by decide : 5 + 1 ≤ 12) |>.trans (power_le L e x))

theorem combined (hc : L.Correct) (b : ℕ) :
    (task x).size ^ b + ((task x).setup + (L.run (task x)).2) ^ 120 +
        x.payload.encode.length + (x.encodeReply (Window.apply L e x).1).length ≤
      ((Window.apply L e x).2) ^ (max b 120 + 2) := by
  have hs : 2 ≤ (Window.apply L e x).2 :=
    (by decide : 2 ≤ 16).trans ((task x).small.trans (size_le L e x))
  rw [Nat.add_assoc _ x.payload.encode.length]
  exact Size.add hs
    (Size.plus hs (Nat.pow_le_pow_left (size_le L e x) b)
      (Nat.pow_le_pow_left (setup_le L e x) 120))
    (Size.up hs (Size.one (io_le L e x hc)) (by omega))

end GI.Faithful.Window.Actual
