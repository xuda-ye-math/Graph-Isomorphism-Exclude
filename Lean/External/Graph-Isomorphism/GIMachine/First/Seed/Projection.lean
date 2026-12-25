module

public import GIReduce.Table.Fibers.Solve
public import GIMachine.Window.Canonical

@[expose] public section

/-!
# Exact compression after faithful numbering

The right-to-left membership decisions agree at each position. This
identifies the entire numbered result in its original order.
-/

namespace GI.Tables.Fibers

open GI.Faithful

theorem compress_map {G : Type} [Group G] {d p : ℕ} (R : Numbered d p G) (xs : List G) :
    (compress R xs).map R.action = compressGenerators (xs.map R.action) :=
  (RAM.Window.compress_map R.action R.injective (member_spec R) groupMember_spec xs).symm

end GI.Tables.Fibers
