module

public import GIReduce.Graph.Rooted.Seed.Group

@[expose] public section

/-!
# The initial generator under any numbering

Both choices of the order of the roots give the same permutation
on two letters. A fixed-point-free permutation sends each bit to
its complement.
-/

namespace GI.Graph.Rooted.Pair.Seed

variable {n : ℕ} (G H : SimpleGraph (Fin n)) (a b : Fin n)

theorem moves (h : Same G H a b) (x : Points G H a b) :
    (generator G H a b).val x ≠ x := by
  rw [generator, dite_eq_left h]
  change Equiv.swap (left G H a b) (right G H a b) x ≠ x
  rcases cases_point G H a b x with rfl | rfl
  · rw [Equiv.swap_apply_left]
    exact (different G H a b).symm
  · rw [Equiv.swap_apply_right]
    exact different G H a b

theorem numbered (e : Points G H a b ≃ Fin (Nat.card (Points G H a b)))
    (x : Points G H a b) :
    (e ((generator G H a b).val x)).val =
      if Same G H a b then 1 - (e x).val else (e x).val := by
  split
  · rename_i h
    have ne := (Fin.val_injective.comp e.injective).ne (moves G H a b h x)
    change (e ((generator G H a b).val x)).val ≠ (e x).val at ne
    have := count G H a b
    omega
  · rename_i h
    rw [generator, dite_eq_right h]
    rfl

end GI.Graph.Rooted.Pair.Seed
