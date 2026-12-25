module

public import GIReduce.Bound.Enumeration.Ordinary.Enlarged
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.General.Recover
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Flow.Values
public import Isomorphism.First.Quartic.Ordinary.RowFocus.Pair

@[expose] public section

/-!
# Correlated matching at a reached auxiliary equation

The reached path supplies the local mass and top bounds. Only the
degree, its work scale, and the chart data will be visible. The two
input cosets are already rebased before the comparison.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Tasks GI.Height GI.Quartic.Large.Linear.Engine
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Quartic.OrdinaryRAM

open GI.Quartic.OrdinaryRAM.Regular

open GI.Quartic.OrdinaryRAM.Regular.RowFocus (Port Ports)
open GI.Bound

namespace General

structure Stage where
  x : Setting
  t : Raised.Plan
  e : ℕ
  j : Internal x.d
  R : Frame j
  k : ℕ
  hd : 5 ≤ x.d
  S : Core t hd k
  rules : Rules
  budget : Bounds t e (lateTable t) rules
  ha : 126 ≤ t.a
  w : ℕ
  v : x.I → ℕ
  adm : ∀ i, Admissible (x.K i) (v i)
  reach : Mixed.Reached R e (state x.K v x.Q w x.n x.s)
  hm : total v ≤ 2 * R.maxLog
  selected : x.C.selected = true
  f : R.ShortAnswers t.rules
  header : Bits

namespace Stage

variable (a : Stage)

abbrev y := a.x.layer a.selected
abbrev same := a.y.jointCommon a.x.U
abbrev pair (hs : a.same = true) := a.y.joint a.x.U hs
abbrev groupAt (hs : a.same = true) := a.y.jointGroup a.x.U hs
abbrev p := Raised.width a.t.a (OrbitSolver.domain a.t)
abbrev n := a.y.size * a.y.width

theorem access (hs : a.same = true) :
    (a.pair hs).FocusOptions a.R a.t.rules a.t.rates a.p a.n := by
  let y := a.y
  let P := y.panelA a.x.U hs
  let A := y.panelB
  let L := y.presentation a.x.U y.initial
  let N := y.presentation a.x.U y.X.r.second
  let V := y.upper a.x.U y.X.r.second
  let i := (a.x.cut.toValid.selected_iff.mp a.selected).choose
  have hw := y.valid.markWidth_total y.accepted y.gamma a.S.order i a.adm a.x.uniform
  let : Finite y.X.Q := Finite.of_injective a.x.U.action a.x.U.injective
  have ht := Mixed.Reached.top a.reach a.S.models a.S.estimates a.budget.paths
  have hX := (Nat.clog_mono_right 2 (y.Xtop y.X.r.second).card_le_card_group).trans ht
  have sz := Mixed.Reached.domain_bound a.reach a.S.models a.S.estimates a.budget.paths
  exact (P.aggregate_enumeration_priced A L N V a.hd a.ha a.budget.paths (a.budget.late a.j)
    sz a.hm hw hX).1

abbrev native : Port a.t.rates :=
  ⟨a.x.d,a.j,a.R,a.t.rules,a.S.tables,a.f,a.header⟩

variable (hs : a.same = true)

def focus (ok : (a.pair hs).test = true) :
    a.native.Program (Option (GeneratorCoset (a.groupAt hs))) :=
  letI := (a.pair hs).faithful.decidableEq
  (a.pair hs).focusDispatch a.S.tables (a.access hs) ok 1 a.y.shift

abbrev decode (z : Option (GeneratorCoset (a.groupAt hs))) :=
  a.x.C.packed (a.y.jointRecover a.x.U hs z)

def dispatch : a.native.Program (Option (GeneratorCoset a.x.H)) :=
  if ok : (a.pair hs).test = true then
    (a.focus hs ok).bind fun z => .done (a.decode hs z)
  else .charge ((a.pair hs).testFee a.t.rates.operation) (.done none)

def program : a.native.Program (Option (GeneratorCoset a.x.H)) :=
  if h : a.same = true then a.dispatch h else .done none

abbrev log := a.native.log a.program
abbrev word := reply a.x.H.subtype (a.native.output a.program)

end Stage
end General
end GI.Quartic.Large.Linear.Jobs.ChartRAM
