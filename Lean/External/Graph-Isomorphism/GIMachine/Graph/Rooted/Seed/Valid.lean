module

public import GIReduce.Graph.Rooted.Seed.Numbering
public import GIMachine.Graph.Rooted.Seed.Initial

@[expose] public section

/-!
# The first tracked list of the layered comparison

The mask contains both roots. Its neighborhood counts are the
original degree colors. Thus the initial reply describes exactly
the chosen generator in the numbering of the current picture.
-/

namespace GI.Graph.Rooted.Pair

variable {n : ℕ} (G H : SimpleGraph (Fin n)) (a b : Fin n)

theorem initial_valid {w : ℕ} (hw : 1 ≤ w) :
    (start_rep G H a b).Valid w 0
      (initial (view G H (start n a.val b.val)) a.val (n+b.val)) := by
  let h := start_rep G H a b
  let p := view G H (start n a.val b.val)
  have hp : p.oldDomain.size = 2 := h.old.size_eq.trans (Seed.count G H a b)
  have left : (p.neighbors a.val).size =
      color (U G H a b) (Seed.left G H a b).val := h.degree (Seed.left G H a b).val
  have right : (p.neighbors (n+b.val)).size =
      color (U G H a b) (Seed.right G H a b).val := h.degree (Seed.right G H a b).val
  refine ⟨Seed.generators G H a b, Nat.mul_le_mul hw hw, initial_count p _ _, ?_⟩
  intro i x
  have hi : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show i.val < 1 from i.isLt))
  have hj : (h.old.index x).val < 2 := (h.old.index x).isLt.trans_eq (Seed.count G H a b)
  have he : (Seed.generators G H a b).elems.get i = Seed.generator G H a b := by
    obtain ⟨i,hi'⟩ := i
    change i = 0 at hi
    subst i
    rfl
  change Packet.readFirst p.oldDomain.size 0 (initial p a.val (n+b.val))
    i.val (h.old.index x).val =
      (h.old.index (((Seed.generators G H a b).elems.get i).val x)).val
  rw [hp, hi, he, initial_image _ _ _ _ hj, left, right]
  exact (Seed.numbered G H a b h.old.index x).symm

end GI.Graph.Rooted.Pair
