module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Leaf
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Interpret
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Projection

@[expose] public section

/-!
# Specializing a settled terminal table to an actual top ticket
-/

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open Layers

open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.Completion
open GI.Faithful.Ordinary.TopPrincipal
open scoped IsMulCommutative GI.Faithful.Layer.Slice


open GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Affine.ChiefScan
open GI.Vector.Affine.Frame.Chief

namespace Visit

variable (x : Visit) (y : x.t.frame.VectorPair) (z : (x.D y).last.child.VectorPair)

def point : Point x.d where
  hd := x.hd
  p := _
  P := Fin x.F.degree
  M := (x.D y).last.child
  m := x.F.degree
  u := x.u.comp (x.D y).last.embed
  view := x.view.child (x.D y).last
  C := (x.D y).series
  main := x.main
  y := z

def terminal : Leaf where
  s := x.port
  correct := x.correct
  priced := x.priced
  z := x.point y z
  hg := (x.D y).last.group_bound x.t.bounded
  hz := (x.D y).last.bounds x.input.1
  hm := Ticket.child_dimension x.q x.t (x.D y).last
  ht := (x.D y).last.order_bound.trans x.order
  a := _
  H := x.U

theorem terminal_eq : (x.terminal y z).query = x.leaf y z := rfl

theorem settled : Settled (x.D y).series := last_search x.input.2.1 y.positive

end Visit


end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External
