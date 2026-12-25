module

public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Run
public import GIReduce.Bound.Ordinary.Elementary.Provenance
public import GIReduce.Bound.Ordinary.Elementary.Homogeneous

@[expose] public section

/-!
# Local coordinate procedures suffice at every homogeneous leaf

The permutation provenance of the final restricted frame supplies
its dimension bound. The inherited group and order bounds suffice
for the table on that frame. Both procedures reuse the same kit.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Completion.Ticket

open GI.Bound GI.Tables GI.Vector.Affine.Frame.Coordinate TopPrincipal
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d a b k R : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Ordinary.Frame j}
    {c q : Rules} {r : Rates} {u : Monomial}

abbrev CoordinatePlans (F : Frame j) (hd : 5 ≤ d) (k a R : ℕ) (u : Monomial) :=
  ∀ (x : Call F hd k) (t : Top x) (C : t.frame.Restriction),
    C.child.Packing C.child.initial a R →
      Engine C.child (u.eval (Scales.mk d).F j.measure)

variable (he : F.Exact) (s : Matching.Kit c q r j a b) (A : CoordinatePlans F hd k a R u)

def coordinateLeaves : Leaves F hd q k a R :=
  fun x t C B y =>
    let h := x.request.task.top_input F t x.request.large
    Fourth.run (C.group_bound t.bounded) (C.bounds h.1) (child_dimension x t C)
      (C.order_bound.trans (x.request.task.top_size F he)) C.simple
      s.extra.support s.service (A x t C B) y

variable (f : ∀ w : F.Request q, w.val.Reply)

theorem coordinate_valid : ValidLeaves (coordinateLeaves he s A) f := by
  intro x t C B y hf
  let h := x.request.task.top_input F t x.request.large
  exact Fourth.correct (C.group_bound t.bounded) (C.bounds h.1) (child_dimension x t C)
    (C.order_bound.trans (x.request.task.top_size F he)) C.simple
    s.extra.support s.service (A x t C B) y f s.correct s.priced hf

theorem coordinate_priced : PricedLeaves (coordinateLeaves he s A) f
    (Fourth.work r a u) (Fourth.calls r a) := by
  intro x t C B y
  let h := x.request.task.top_input F t x.request.large
  exact Fourth.priced (C.group_bound t.bounded) (C.bounds h.1) (child_dimension x t C)
    (C.order_bound.trans (x.request.task.top_size F he)) C.simple
    s.extra.support s.service (A x t C B) y f s.priced le_rfl

end GI.Faithful.Ordinary.Elementary.Completion.Ticket
