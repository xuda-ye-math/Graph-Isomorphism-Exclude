module

public import GITheory.FPT.Classification
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Columns.Actual
public import GIReduce.Vector.Affine.Quartic.Principal
public import GIReduce.Vector.Affine.Quartic.Leaf
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Chief
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Price

@[expose] public section

/-!
# Principal tickets with an internally constructed homogeneous solver

Run chief search on the top and compose all strict restrictions. Build
the fourth-power table from the resulting series on the last subgroup.
Only the ordinary table reduction can submit external requests.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Completion.Ticket

open GI.Bound GI.Tables GI.Vector.Affine.Frame.Coordinate TopPrincipal
open Frame.Raised.TopService
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d a k : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Ordinary.Frame j}
    {q : Rules} {r : Rates}

def quarticWork (r : Rates) (a : ℕ) :=
  TopPrincipal.Quartic.work r (TopPrincipal.Quartic.leafWork r a GI.Vector.Affine.Frame.Coordinate.localPrice)

def quarticCalls (r : Rates) (a : ℕ) := principalCalls r (Fourth.calls r a)

variable (he : F.Exact) (H : Matching.Support q r Available.extent j)
    (U : Matching.Support q r (Matching.extent a) j) (T : Tables.Reduction r d)
    (main : GI.CFSG.Factors)

def chiefResult (x : Call F hd k) (t : Top x) (hn : 0 < t.frame.dimension) :=
  GI.Vector.Affine.Frame.Chief.descend t.frame
    (x.request.task.top_input F t x.request.large).2.1 hn

def quarticLeaf (x : Call F hd k) (t : Top x) (hn : 0 < t.frame.dimension) :
    Last F q (chiefResult x t hn).last :=
  let D := chiefResult x t hn
  let C := D.last
  let hg := C.group_bound t.bounded
  let h := x.request.task.top_input F t x.request.large
  let L := D.series.actualTable hd main
  Fourth.run hg (C.bounds h.1) (child_dimension x t C)
    (C.order_bound.trans (x.request.task.top_size F he)) C.simple U T L.engine

def quartic : Principal F hd q k :=
  fun x t y =>
    let h := x.request.task.top_input F t x.request.large
    TopPrincipal.Quartic.run t.bounded h.1 (x.request.task.top_size F he)
      H T (chiefResult x t y.positive) y (quarticLeaf he U T main x t y.positive)

theorem quartic_correct (hT : T.Correct) (hp : T.Priced)
    (x : Call F hd k) (t : Top x) (y : t.frame.VectorPair) (f : F.ShortAnswers q)
    (hf : Frame.ValidShort f (quartic he H U T main x t y)) :
    y.Good ((quartic he H U T main x t y).run f) := by
  let D := chiefResult x t y.positive
  let C := D.last
  let h := x.request.task.top_input F t x.request.large
  apply TopPrincipal.Quartic.correct t.bounded h.1 (x.request.task.top_size F he)
    H T D y (quarticLeaf he U T main x t y.positive) f h.2.1 hT hp _ hf
  exact fun z => Fourth.correct (C.group_bound t.bounded) (C.bounds h.1)
    (child_dimension x t C) (C.order_bound.trans (x.request.task.top_size F he))
    C.simple U T (D.series.actualTable hd main).engine z f hT hp

theorem quartic_confined (x : Call F hd k) (t : Top x) (y : t.frame.VectorPair) :
    Confined (quartic he H U T main x t y) := by
  let D := chiefResult x t y.positive
  let C := D.last
  let h := x.request.task.top_input F t x.request.large
  apply TopPrincipal.Quartic.confined t.bounded h.1 (x.request.task.top_size F he)
    H T D y (quarticLeaf he U T main x t y.positive)
  exact fun z => Confined.coordinate T (C.group_bound t.bounded) (C.bounds h.1)
    (C.order_bound.trans (x.request.task.top_size F he)) C.simple
    (child_dimension x t C) U (D.series.actualTable hd main).engine z

theorem quartic_priced (hp : T.Priced)
    (x : Call F hd k) (t : Top x) (y : t.frame.VectorPair) (f : F.ShortAnswers q) :
    (quartic he H U T main x t y).localCost f ≤
      (quarticWork r a).eval (GI.Quartic.workScale d) j.measure ∧
    ((quartic he H U T main x t y).requests f).length ≤
      (quarticCalls r a).eval (Scales.mk d).P j.measure := by
  let D := chiefResult x t y.positive
  let C := D.last
  let hg := C.group_bound t.bounded
  let h := x.request.task.top_input F t x.request.large
  have hm := child_dimension x t C
  have hw := C.child.action.weight_pos (C.child.commutant_field C.simple C.positive)
  have hb := localBudget_le hd hw ((by decide : 2 ≤ 16).trans j.min_measure)
    (TopPrincipal.Quartic.weight_bound hm) hm
  apply TopPrincipal.Quartic.priced (u := TopPrincipal.Quartic.leafWork r a GI.Vector.Affine.Frame.Coordinate.localPrice)
    (v := Fourth.calls r a) t.bounded h.1 (x.request.task.top_size F he)
    H T D y (quarticLeaf he U T main x t y.positive) f hp
  exact fun z => TopPrincipal.Quartic.leaf_priced (C.bounds h.1) hm
    (D.series.actualTable hd main) z hg
    (C.order_bound.trans (x.request.task.top_size F he)) C.simple U T f hp hb

end GI.Faithful.Ordinary.Elementary.Completion.Ticket
