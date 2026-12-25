module

public import GIMachine.First.Quartic.Restriction.Size
public import Isomorphism.First.Caller.Primitive.Growth

@[expose] public section

/-!
# Rectangles with compact answers in the active caller
-/

namespace GI.RAM.First.Quartic.Restriction

open GI.Tables GI.Tables.Label
open GI.Faithful (Numbered Perm)

variable {H I J : Type} [Group H] {d p n m : ℕ} (R : Numbered d p H)
    (L : Side H I) (B : Side H J) (c : Grid H I J)

open GI.Graph.FirstPlans.Frame.Layers

theorem rect_size (hn : 2 ≤ n) (hp : p+1 ≤ n) (hl : L.rows.length ≤ n)
    (hb : B.rows.length ≤ n) (hc : Small p c) :
    (rect R L B c).length ≤ n^15 :=
  rect_size_of_cells R L B c hn hp hl hb
    (fun i j => Primitive.display_length R (c i j) (hc i j) hp hn)

end GI.RAM.First.Quartic.Restriction
