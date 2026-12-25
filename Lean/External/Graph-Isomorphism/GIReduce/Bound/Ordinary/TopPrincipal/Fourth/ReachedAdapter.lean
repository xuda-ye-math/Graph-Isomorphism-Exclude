module

public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Reached
public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Adapter

@[expose] public section

/-!
# Coordinate plans on the actual output of the packing algorithm

The choice of the final subgroup and its packet is fixed by the chain.
A certificate proved by induction on that algorithm can therefore be
used without a hypothesis on unrelated packings.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Completion.Ticket

open GI.Bound GI.Tables GI.Vector.Affine.Frame.Coordinate TopPrincipal
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d a b k R : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Ordinary.Frame j}
    {c q : Rules} {r : Rates} {u : Monomial}

abbrev lastChain (aut : Simple.ExceptionalAut.{0} d a) (R : ℕ) (x : Call F hd k)
    (t : Top x) (hn : 0 < t.frame.dimension) :=
  reached aut (x.request.task.top_input F t x.request.large).2.1 R hn

abbrev ReachedPlans (F : Frame j) (hd : 5 ≤ d) (k : ℕ)
    (aut : Simple.ExceptionalAut.{0} d a) (R : ℕ) (u : Monomial) :=
  ∀ (x : Call F hd k) (t : Top x) (hn : 0 < t.frame.dimension),
    Engine (lastChain aut R x t hn).last.child (u.eval (Scales.mk d).F j.measure)

variable (he : F.Exact) (s : Matching.Kit c q r j a b)
    (aut : Simple.ExceptionalAut.{0} d a) (A : ReachedPlans F hd k aut R u)

def onLast (x : Call F hd k) (t : Top x) (hn : 0 < t.frame.dimension) :
    Last F q (lastChain aut R x t hn).last :=
  let C := (lastChain aut R x t hn).last
  let h := x.request.task.top_input F t x.request.large
  Fourth.run (C.group_bound t.bounded) (C.bounds h.1) (child_dimension x t C)
    (C.order_bound.trans (x.request.task.top_size F he)) C.simple
    s.extra.support s.service (A x t hn)

def onChain : Principal F hd q k :=
  fun x t y =>
    let h := x.request.task.top_input F t x.request.large
    principalAt t.bounded h.1 (x.request.task.top_size F he) (Available.fromKit s)
      s.service aut h.2.1 R y (onLast he s aut A x t y.positive)

variable (f : Active.Answers F hd q k)

theorem onChain_correct : Correct (onChain he s aut A) f := by
  intro x t y hf
  let C := (lastChain aut R x t y.positive).last
  let h := x.request.task.top_input F t x.request.large
  apply principal_good_of_reached t.bounded h.1 (x.request.task.top_size F he)
    (Available.fromKit s) s.service aut h.2.1 R y (onLast he s aut A x t y.positive)
    (Active.old f) s.correct s.priced _ hf
  exact fun z => Fourth.correct (C.group_bound t.bounded) (C.bounds h.1) (child_dimension x t C)
    (C.order_bound.trans (x.request.task.top_size F he)) C.simple
    s.extra.support s.service (A x t y.positive) z (Active.old f) s.correct s.priced

theorem onChain_priced : Priced (onChain he s aut A) f
    (principalWork r (Fourth.work r a u)) (principalCalls r (Fourth.calls r a)) := by
  intro x t y
  let C := (lastChain aut R x t y.positive).last
  let h := x.request.task.top_input F t x.request.large
  apply principal_priced_of_reached t.bounded h.1 (x.request.task.top_size F he)
    (Available.fromKit s) s.service aut h.2.1 R y (onLast he s aut A x t y.positive)
    (Active.old f) s.priced
  exact fun z => Fourth.priced (C.group_bound t.bounded) (C.bounds h.1) (child_dimension x t C)
    (C.order_bound.trans (x.request.task.top_size F he)) C.simple
    s.extra.support s.service (A x t y.positive) z (Active.old f) s.priced le_rfl

end GI.Faithful.Ordinary.Elementary.Completion.Ticket
