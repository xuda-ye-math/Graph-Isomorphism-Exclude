module

public import GIMachine.First.Quartic.Restriction.Matrix
public import GIReduce.Table.Encoding

@[expose] public section

/-!
# Size of a rectangular subproblem

The bounds hold for unbalanced tables, including a rectangle with no
columns. A repeated semantic row is counted separately at each occurrence.
-/

namespace GI.RAM.First.Quartic.Restriction

open GI.Tables GI.Tables.Label
open GI.Faithful (Numbered Perm)

variable {H I J : Type} [Group H] {d p n m : ℕ} (R : Numbered d p H)
    (L : Side H I) (B : Side H J) (c : Grid H I J)

theorem side_size (hn : 2 ≤ n) (hp : p+1 ≤ n) (hl : L.rows.length ≤ n) :
    (side R L).length ≤ n^4 :=
  Size.list (Codec.permutation p) _ hn (Size.one (by rw [List.length_map]; exact hl))
    (by decide : 1 ≤ 2) (fun g _ => Size.permutation hp g)

theorem matrix_size (hn : 2 ≤ n) (hl : L.rows.length ≤ n) (hb : B.rows.length ≤ n)
    (hc : ∀ i j, (cell R (c i j)).length ≤ n^7) :
    (matrix R L B c).length ≤ n^11 := by
  rw [matrix_vector]
  exact Size.vector _ _ hn hl (by decide : 1 ≤ 9) fun i =>
    Size.vector _ _ hn hb (by decide : 1 ≤ 7) fun j => hc (L.rows.get i) (B.rows.get j)

theorem rect_size_of_cells (hn : 2 ≤ n) (hp : p+1 ≤ n) (hl : L.rows.length ≤ n)
    (hb : B.rows.length ≤ n) (hc : ∀ i j, (cell R (c i j)).length ≤ n^7) :
    (rect R L B c).length ≤ n^15 := by
  have prefixBound (w : Bits) (hw : w.length ≤ n^4) : 2*w.length + 1 ≤ n^6 :=
    Size.add hn (Size.mul (Size.one hn) hw) (Nat.one_le_pow _ _ (by omega))
  rw [rect,First.Labels.pair_length,First.Labels.pair_length]
  have left := prefixBound _ (side_size R L hn hp hl)
  have right := prefixBound _ (side_size R B hn hp hb)
  have body := matrix_size R L B c hn hl hb hc
  exact Size.up hn (Size.plus hn left (Size.plus hn right body)) (by decide)

end GI.RAM.First.Quartic.Restriction
