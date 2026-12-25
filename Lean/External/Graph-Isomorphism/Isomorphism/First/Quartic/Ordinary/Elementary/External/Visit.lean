module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Top.Service
public import GIReduce.Bound.Enumeration.Ordinary.Top.Ticket
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import GITheory.FPT.Classification
public import GITheory.FPT.Estimates
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Ambient
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Select
public import GIReduce.Bound.Ordinary.Enlarge.QuarticTop.Service

@[expose] public section

/-!
# Instantiating the actual ticket on a fixed numbered quotient
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open Layers

open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.Completion
open GI.Faithful.Ordinary.TopPrincipal
open scoped IsMulCommutative GI.Faithful.Layer.Slice

/-- The short answering function here belongs to the unpromoted frame. -/
structure Visit where
  d : ℕ
  hd : 5 ≤ d
  j : Internal d
  F : Frame j
  he : F.Exact
  k : ℕ
  q : Elementary.Call F hd k
  t : Ticket.Top q
  r : Tables.Rates
  T : Tables.Reduction r d
  correct : T.Correct
  priced : T.Priced
  main : GI.CFSG.Factors
  f : F.ShortAnswers (Frame.Enumeration.Top.rules r)
  n : ℕ

namespace Visit

variable (x : Visit)

abbrev u := (x.q.request.task.top x.F).range.subtype

def view : Affine.Descent.View x.t.frame x.u where
  e := Equiv.refl _
  points := List.map_id _
  action := by
    intro g y
    change ((RightAction.ofPerm x.u).toPerm g) y = x.u g y
    rw [RightAction.toPerm_ofPerm]

def port : Port :=
  ⟨x.d,x.hd,x.j,x.F,Frame.Enumeration.Top.rules x.r,x.r,x.T,x.f,Codec.nat.put x.n⟩

abbrev H := (Frame.Enumeration.Top.support x.r x.j).1
abbrev U := (Frame.Enumeration.Top.support x.r x.j).2
abbrev input := x.q.request.task.top_input x.F x.t x.q.request.large
abbrev order := x.q.request.task.top_size x.F x.he

def b : Problem where
  s := x.port
  main := x.main
  p := _
  m := x.F.degree
  M := x.t.frame
  x := x.t.job
  u := x.u
  view := x.view
  hg := x.t.bounded
  hz := x.input.1
  ht := x.order
  H := x.H
  a := _
  aut := x.main.aut
  hs := x.input.2.1
  hw := x.t.wide x.q.request.large
  A := Ticket.enumeration x.he x.H x.U x.T x.main x.q x.t

abbrev service := (Frame.Enumeration.Top.equations x.he x.T x.correct x.priced x.main).run x.q x.t

theorem service_eq : x.b.query = x.service := rfl

variable (y : x.t.frame.VectorPair)

abbrev D := Ticket.chiefResult x.q x.t y.positive
abbrev leaf := Ticket.enumerationLeaf x.he x.U x.T x.main x.q x.t y.positive

theorem leaf_good (z : (x.D y).last.child.VectorPair) (h : x.port.valid (x.leaf y z)) :
    z.Good ((x.leaf y z).run x.f) := by
  let C := (x.D y).last
  have hg := C.group_bound x.t.bounded
  exact Fourth.correct hg (C.bounds x.input.1) (Ticket.child_dimension x.q x.t C)
    (C.order_bound.trans x.order) C.simple x.U x.T
    ((x.D y).series.enumerationTable x.hd x.main) z x.f x.correct x.priced h

def board : Board where
  b := x.b
  D := x.D y
  pair := y
  A := x.leaf y
  exact := x.leaf_good y
  correct := x.correct
  priced := x.priced

theorem board_eq : (x.board y).plan = x.b.A y := rfl

end Visit

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External
