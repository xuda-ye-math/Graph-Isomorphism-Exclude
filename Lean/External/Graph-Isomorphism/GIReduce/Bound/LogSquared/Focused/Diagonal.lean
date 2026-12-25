module

public import GIReduce.Bound.LogSquared.Focused.Price

@[expose] public section

/-!
# Comparison of two shifted actions

The two labels provide a linkage on the square. The original top
controls every split in this walk, irrespective of the number of
possible images of a row.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Focused
open GI.Bound GI.Faithful GI.Faithful.Ordinary
variable {d w u N : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

open GI.Faithful.Linked
variable {G Q B : Type} [Group G] [Group Q] {s m n k a l W work calls fee : ℕ}
    {R : Numbered d s G} {t : Linked.Input d m s k n G Q}

namespace Diagonal
variable (P : TablesAt F c w u N work calls)
    (H : Capacity F c w u N a Q) (hn : W^42 ≤ N)
    (x : Paired d m s k n G Q) (hw : x.width^3 ≤ W)
    (hc : GammaHat d G) (hr : ∀ i, Nat.card (x.B.fiber i) ≤ a)
    (ht : x.test = true) (y z : Perm n)

def route : Route (x.diagonal y z) x.parts F c w u N a W work calls where
  tables := P
  space := H
  packets := hn
  width := hw
  parts := x.parts_width
  pad := x.focusPad.trans hw
  rows := x.movingRows y z hc hr
  link := x.B.linkage _ (x.test_iff.mp ht)

variable [DecidableEq G] (fee : ℕ) (f : Inputs F c w u)

def run : Dialogue F c w u (Answer G) :=
  .charge fee ((route P H hn x hw hc hr ht y z).solve fee)

theorem correct (ok : Checks f (run P H hn x hw hc hr ht y z fee)) :
    values ((run P H hn x hw hc hr ht y z fee).run f) = x.B.equalizer y z :=
  ((route P H hn x hw hc hr ht y z).solve_exact fee f ok).trans (x.B.equalizer_exact y z)

theorem short : Tables.Compact m ((run P H hn x hw hc hr ht y z fee).run f) :=
  (route P H hn x hw hc hr ht y z).solve_short fee f

theorem price :
    let L := run P H hn x hw hc hr ht y z fee
    L.localCost f ≤ fee + Route.effort W W fee work ∧
      (L.requests f).length ≤ Route.count W W calls := by
  have hk : k ≤ W := (le_of_lt x.dimensions.2.2.1).trans
    ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans hw)
  obtain ⟨hw',hc'⟩ := (route P H hn x hw hc hr ht y z).uniform fee f hk
  exact ⟨Nat.add_le_add_left hw' _,hc'⟩

end Diagonal
end GI.LogSquared.Wide.Focused
end
