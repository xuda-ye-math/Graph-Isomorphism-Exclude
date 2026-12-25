module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.RowInitial.Credit
public import Isomorphism.First.Quartic.Ordinary.RowFocus.Pair
public import Isomorphism.First.Quartic.Ordinary.RowTwin.Measured

@[expose] public section

/-!
# The real initial comparison at a reached mixed ticket

The site and its raw correlation are proof indices. The comparison
will receive only the measured wire. Its external port uses the
unchanged measure of the invocation, including on a proper subframe.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison.Initial

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open Layers

open GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.Faithful.Linked
open RowFocus

variable {t : Raised.Plan} {T : ∀ d, 5 ≤ d → Tables.Reduction t.rates d}

structure Visit (t : Raised.Plan) where
  d : ℕ
  hd : 5 ≤ d
  e : ℕ
  k : ℕ
  U : Installation t e hd k
  a : Invocation U
  y : Mixed.Ticket a.R e
  hp : FrameTable.Pointwise y.frame
  w : GeneratorCoset (y.job.cover.group × y.job.cover.group)

namespace Visit

variable (v : Visit t)

abbrev s := v.a.site v.y
abbrev plan := Early.plan v.s v.w
abbrev init := Early.initial v.s v.w
abbrev recorded := source v.plan
abbrev entry := Entry.base v.s v.hp v.w false
abbrev x := v.entry.x
abbrev D := (Early.stage v.s).diagonal v.w
abbrev port : Port t.rates :=
  ⟨v.d,v.a.j,v.a.R,t.rules,v.U.S.tables,v.s.f,Codec.nat.put v.a.j.measure⟩

theorem options : v.D.FocusOptions v.a.R t.rules t.rates (Raised.width t.a t.domain)
    (v.x.s.largest v.w) :=
  Raised.options v.x.s v.w v.U.S.order (v.U.S.scope v.U.h.paths v.y)
    (v.U.S.kit v.a.j).grant.toBudget

theorem passes : v.D.test = true := (v.x.s.left v.w).passes (v.x.s.right v.w)

abbrev equality := (((Early.stage v.s).left v.w).pair_injective ((Early.stage v.s).right v.w)).decidableEq

theorem payload : v.recorded.v = v.x.visible := by
  dsimp only [recorded,source,plan,Early.plan]
  rfl

theorem log : v.recorded.log = v.port.log v.init.body := by
  dsimp only [recorded,source,plan,Early.plan]
  rfl

private theorem reply {d : ℕ} {j : Internal d} {F : Frame j}
    (a : F.Stage false) (w : GeneratorCoset (j.cover.group × j.cover.group))
    (z : Option (GeneratorCoset (a.pairs w))) :
    QuarticJoined.reply ((a.left w).pairNumbered (a.right w)) z =
      Solvable.reply (a.diagonal w).cover z := rfl

theorem output : v.recorded.answer = Solvable.reply v.D.cover (v.port.output v.init.body) := by
  dsimp only [recorded,source,plan,Early.plan,init,Port.output,port]
  exact reply (Early.stage v.s) v.w _


end Visit
end GI.Quartic.OrdinaryRAM.Regular.Comparison.Initial

