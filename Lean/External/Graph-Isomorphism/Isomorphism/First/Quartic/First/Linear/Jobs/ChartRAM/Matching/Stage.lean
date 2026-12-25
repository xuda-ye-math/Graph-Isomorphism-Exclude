module

public import GIReduce.Bound.Enumeration.Ordinary.Enlarged
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Matching.Play
public import GIReduce.Abelian.Preliminary.Enumeration.Match.Step

@[expose] public section

/-!
# Instantiating the matching script at the first stage

The setup retains exactly the width and top bounds used in the
semantic matching step. These prove access to the existing table
port. The code of the stage uses no numerical witness for the bounds.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.Faithful.Ordinary GI.RAM.ShortRead.Pullback
open GI.Quartic.OrdinaryRAM.Regular GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.RowFocus (Port Ports)

namespace Matching

open GI.Bound GI.Tasks GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Enumeration

structure Stage where
  x : Setting
  t : Raised.Plan
  e : ℕ
  j : Internal x.d
  l : Internal x.d
  R : Frame j
  F : Frame l
  ord : Simple.ExceptionalOrder.{0} x.d t.a
  hd : 5 ≤ x.d
  ha : 126 ≤ t.a
  scope : R.Raised F (OrbitSolver.domain t) t.depth
  allotted : Raised.Late.Available t (lateTable t) j
  price : Mixed.Budget t e
  T : Tables.Reduction t.rates x.d
  correct : T.Correct
  priced : T.Priced
  size : x.s ≤ l.measure
  rows : Fintype.card x.I ≤ l.measure^(13*12)
  width : ∀ i, Nat.clog 2 (Nat.card (x.K i)) ≤ F.maxLog
  top : Nat.clog 2 (Nat.card x.Q) ≤ F.topLog
  f : R.ShortAnswers t.rules
  header : Bits

namespace Stage

variable (a : Stage) (selected : a.x.C.selected = true)

abbrev layer := a.x.layer selected
abbrev accepted (selected : a.x.C.selected = true) :=
  (a.layer selected).sameTop a.x.U a.x.M = true

theorem access (hs : a.accepted selected) :
    ((a.layer selected).pair a.x.U a.x.M hs).FocusOptions a.R a.t.rules a.t.rates
      (Raised.width a.t.a (OrbitSolver.domain a.t)) (a.layer selected).width := by
  let y := a.layer selected
  let P := y.leftPanel a.x.U a.x.M hs
  let A := y.rightPanel
  let L := y.presentation a.x.U (y.matched a.x.M)
  let N := y.presentation a.x.U y.X.r.second
  let V := y.upper a.x.U y.X.r.second
  have hw := y.valid.markWidth_log y.accepted y.gamma a.ord a.width
  let : Finite y.X.Q := Finite.of_injective a.x.U.action a.x.U.injective
  have hX := (Nat.clog_mono_right 2 (y.Xtop y.X.r.second).card_le_card_group).trans a.top
  exact (P.heavy_priced_enumeration A L N V a.hd a.ha a.scope (paired a.allotted)
    a.size a.rows hw hX (Match.Motion.row_size y.num y.width)).1

def call (selected : a.x.C.selected = true) : Call a.t.rates where
  x := a.layer selected
  U := a.x.U
  hu := a.x.top
  M := a.x.M
  hM := a.x.computed
  j := a.j
  F := a.R
  c := a.t.rules
  table := a.T
  f := a.f
  header := a.header
  p := Raised.width a.t.a (OrbitSolver.domain a.t)
  access := a.access selected

end Stage
end Matching
end GI.Quartic.Large.Linear.Jobs.ChartRAM


