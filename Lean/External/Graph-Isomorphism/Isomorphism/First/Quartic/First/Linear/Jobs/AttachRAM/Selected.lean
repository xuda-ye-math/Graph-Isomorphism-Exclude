module

public import GIReduce.Abelian.Preliminary.Enumeration.GeneralCenters.Action
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.PairJob
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.General.Run

@[expose] public section

/-!
# The selected simultaneous controller

The three services share a single ordinary environment and a single
answer function. The initial matching service uses the original
normalized pair. The two later services receive the tests produced
by the split dialogue, including tests reached on arbitrary replies.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.AttachRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Abelian.Preliminary GI.Service GI.RAM.ShortRead.Pullback
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Engine
open ChartRAM GI.Height

structure Selected where
  y : Comparison
  hn : ¬ y.x.blank
  hs : y.x.C.selected = true
  empty : y.x.C.EmptyClip

namespace Selected

variable (u : Selected)

abbrev x := u.y.x.setting u.hn
abbrev double : Pairing := ⟨u.x,u.hs⟩
abbrev t := u.double.center
abbrev TestAt := GeneralCenters.Step u.x.H
abbrev Result := Tables.Answer u.x.H
abbrev Pair := u.double.Pair
abbrev Program := GI.Query (@Stage.Reply u.x.H u.x.H (u.x.H × u.x.H)) u.Result
abbrev transcript : u.Program := GeneralCenters.script u.x.C u.x.B u.x.simple

def stage : General.Stage where
  x := u.x
  t := u.y.t
  e := u.y.e
  j := u.y.j
  R := u.y.R
  k := u.y.k
  hd := u.y.x.hd
  S := u.y.S
  rules := u.y.rules
  budget := u.y.budget
  ha := u.y.large
  w := u.y.w
  v := u.y.v
  adm := u.y.adm
  reach := u.y.reach
  hm := u.y.localMass
  selected := u.hs
  f := u.y.f
  header := false :: Codec.nat.put u.y.j.measure

abbrev beginTest := GeneralCenters.first u.x.C u.x.simple
abbrev start := u.stage.fragment u.y.gate u.y.go u.y.normalized
abbrev plain : u.x.cut.toValid.plain_cut.Geometry u.x.L :=
  ⟨u.x.geometry.action,u.x.geometry.degree,u.x.geometry.linked,u.x.geometry.rows⟩

abbrev ordinary (p : u.double.TestPair) :=
  GeneralCenters.enumerationOrdinary u.x.cut.toValid u.x.B u.x.gen u.x.gamma p u.x.L u.plain u.y.hw
    u.x.moves u.x.uniform u.y.S.models u.y.S.estimates u.y.adm u.y.pos u.y.go u.y.price
    u.y.x.hd u.y.reach u.y.hl u.hs (gate := u.y.gate)

abbrev centers (p : u.Pair) :=
  u.x.cut.enumerationCenters u.x.B u.x.gen u.x.gamma p u.x.L u.x.geometry u.y.hw u.x.moves
    u.x.uniform u.y.S.models u.y.S.estimates u.y.adm u.y.go u.y.price u.y.x.hd
    u.y.reach u.y.hl (gate := u.y.gate)

abbrev handlers :=
  GeneralCenters.assemble u.x.B u.x.simple u.y.gate u.y.go (total u.y.v)
    (work u.y.t u.y.j) (calls u.y.t u.y.j) u.x.cut.toValid u.hs u.x.uniform u.x.gen
    u.start u.ordinary u.centers

abbrev piece (z : u.TestAt) := u.handlers.piece z
abbrev records (z : u.TestAt) (l : Script) :=
  Callback.visible u.y.A u.y.P u.y.f u.y.node ((u.piece z).visits u.y.f)
    ((u.piece z).body.requests u.y.f) l
abbrev value (z : u.TestAt) := (u.piece z).body.run u.y.f

abbrev tests (q : u.Program) := q.requests u.value
abbrev raw (q : u.Program) := q.run u.value
abbrev output (q : u.Program) := reply u.x.H.subtype (u.raw q)
abbrev response := reply u.x.H.subtype (u.x.C.packed (u.raw u.transcript))

theorem match_call (z : Test u.x.H) :
    u.records (.matching z) u.stage.log ∧
      u.stage.word = reply u.x.H.subtype (u.value (.matching z)) :=
  u.stage.physical u.y.gate u.y.normalized u.y.A u.y.P u.y.node rfl

theorem center_call (p : u.Pair) :
    ∃ l : Script, u.records (.centers p) l ∧
      u.t.Answers u.y.x.hd u.y.x.masked p l (u.value (.centers p)) :=
  u.t.physical u.y.x.hd u.y.x.masked p u.y.hw u.y.S.models u.y.S.estimates u.y.adm
    u.y.A u.y.P u.y.f u.y.node u.y.price u.y.reach u.y.hl u.y.gate u.y.size u.y.good

end Selected

end GI.Quartic.Large.Linear.Jobs.AttachRAM
