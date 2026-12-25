module

public import Isomorphism.First.Quartic.Ordinary.Exit.Bound
public import Isomorphism.First.Quartic.Ordinary.RowSource.Top
public import GIMachine.Quartic.Aligned.Common.Fields

@[expose] public section

/-!
# Carrying the top action with ordinary frames

The extra list has one image for each cover generator. Bounding its
degree separately keeps the estimate valid even for zero slots.
-/

namespace GI.Quartic.Large

open GI.RAM GI.Faithful GI.Tables GI.Quartic.OrdinaryRAM.Regular

variable {d : ℕ} {j : Internal d} (F : Ordinary.Frame j)

theorem top_bound : (Layers.top F).length ≤ j.measure^5 := by
  have hn : 2 ≤ j.measure := le_trans (by decide : 2 ≤ 16) j.min_measure
  have hd := (Nat.add_le_add_right F.degree_le 1).trans j.header.1
  have hg : (j.cover.generators.map F.top).length ≤ j.measure := by
    rw [List.length_map]
    exact j.header.2.1
  have hl := Size.list (Codec.permutation F.degree) (j.cover.generators.map F.top)
    hn (Size.one hg) (by decide : 1 ≤ 2) (fun g _ => Size.permutation hd g)
  rw [Layers.top,List.length_append,Codec.nat_length]
  exact Size.plus hn (Size.one hd) hl

theorem visible_bound :
    (Driver.frame (Layers.top F) ++ shortWord F).length ≤ j.measure^8 := by
  have hn : 2 ≤ j.measure := le_trans (by decide : 2 ≤ 16) j.min_measure
  have hw := Size.mul (Size.one hn) (top_bound F)
  rw [List.length_append,Driver.frame_length]
  exact Size.plus hn (Size.plus hn hw (Size.one (show 1 ≤ j.measure by omega)))
    (shortWord_bound F)

namespace Linear.Engine.Exit

theorem visible_size (x : Sample) (G : Ordinary.Frame x.j) {N measure : ℕ}
    (hn : 2 ≤ N) (hm : measure ≤ N) (hj : x.j.measure ≤ N) :
    (Codec.nat.put measure ++ (Driver.frame (Layers.top G) ++ shortWord G)).length ≤ N^9 := by
  rw [List.length_append,Codec.nat_length]
  exact Size.plus hn (Size.add hn (Size.one hm) (Size.one (show 1 ≤ N by omega)))
    ((visible_bound G).trans (Nat.pow_le_pow_left hj _))

end Linear.Engine.Exit

end GI.Quartic.Large
