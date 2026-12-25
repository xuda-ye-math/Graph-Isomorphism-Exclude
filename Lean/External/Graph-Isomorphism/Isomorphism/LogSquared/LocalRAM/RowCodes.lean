module

public import Isomorphism.LogSquared.LocalRAM.PacketMove
public import Isomorphism.First.Quartic.Ordinary.RowDisplay.Labels
public import Isomorphism.First.Quartic.Ordinary.RowDisplay.Side
public import GIMachine.Quartic.Aligned.Joined.Control

@[expose] public section

/-!
# Row words for the shortened and expanded representations
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

namespace Bilateral

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.LogSquared.Feedback

structure Row where
  u : StageInput
  w : u.Pair

namespace Row

variable (x : Row)

abbrev lo := x.u.stage false
abbrev hi := x.u.stage true

abbrev left := Wide.Rows.left x.lo x.w
abbrev right := Wide.Rows.right x.lo x.w
abbrev short := early x.u.hd x.u.m x.w x.lo
abbrev shortState := Initial x.w x.lo
abbrev shortNumber := x.left.pairNumbered x.right
abbrev shortCode := QuarticJoined.reply x.shortNumber

abbrev longLeft := x.hi.left x.w
abbrev longRight := x.hi.right x.w
abbrev Join := x.hi.Joined x.w
abbrev long (J : x.Join) := late x.u.hd x.u.m x.w x.hi J
abbrev longState := Expanded x.w x.hi
abbrev longNumber := x.longLeft.covers x.longRight
abbrev longCode := QuarticJoined.reply x.longNumber
abbrev longFirst := MonoidHom.fst x.longLeft.projection.hull x.longRight.projection.hull
abbrev longSecond := MonoidHom.snd x.longLeft.projection.hull x.longRight.projection.hull

abbrev small : Panel where
  d := x.u.d
  m := x.u.j.degree
  s := x.u.F.degree
  k := ((x.lo.source x.w).layer false).count
  n := Marks.count x.u.F false
  G := (x.lo.source x.w).D
  Q := (x.lo.source x.w).Q
  x := Marks.presented false (x.lo.source x.w)

abbrev large : Panel where
  d := x.u.d
  m := x.u.j.degree
  s := x.u.F.degree
  k := ((x.hi.source x.w).layer true).count
  n := x.u.F.markCount true
  G := (x.hi.source x.w).D
  Q := (x.hi.source x.w).Q
  x := (x.hi.source x.w).presented true

abbrev smallLeft := (x.small.side x.left).grouped
abbrev smallRight := (x.small.side x.right).grouped
abbrev largeLeft := x.large.side x.longLeft
abbrev largeRight := x.large.side x.longRight

end Row

end Bilateral
end GI.LogSquared.Wide.Wire
end
