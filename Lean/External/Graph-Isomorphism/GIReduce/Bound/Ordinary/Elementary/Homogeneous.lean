module

public import GIReduce.Bound.Ordinary.Elementary.Refined
public import GIReduce.Bound.Ordinary.TopPrincipal.Price

@[expose] public section

/-!
# Top elimination with a homogeneous service

Compose all principal restrictions before invoking any leaf
service. All ordered vector pairs for a given top equation see
the same final restriction and packing. A second compatible
table is unnecessary.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Completion.Ticket

open GI.Bound GI.Tables
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d a b k R : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Ordinary.Frame j}
    {c q : Rules} {r : Rates} {u v : Monomial}

abbrev Leaves (F : Frame j) (hd : 5 ≤ d) (q : Rules) (k a R : ℕ) :=
  ∀ (x : Call F hd k) (t : Top x), TopPrincipal.Leaf F q t.frame a R

def ValidLeaves (A : Leaves F hd q k a R) (f : ∀ u : F.Request q, u.val.Reply) : Prop :=
  ∀ x t C B y, (∀ w ∈ (A x t C B y).requests f, w.val.Good (f w)) →
    y.Good ((A x t C B y).run f)

def PricedLeaves (A : Leaves F hd q k a R) (f : ∀ u : F.Request q, u.val.Reply)
    (u v : Monomial) : Prop :=
  ∀ x t C B y, (A x t C B y).localCost f ≤ u.eval (Scales.mk d).F j.measure ∧
    ((A x t C B y).requests f).length ≤ v.eval (Scales.mk d).P j.measure

variable (he : F.Exact) (s : Matching.Kit c q r j a b)
    (aut : Simple.ExceptionalAut.{0} d a) (A : Leaves F hd q k a R)

def principal : Principal F hd q k :=
  fun x t =>
    let h := x.request.task.top_input F t x.request.large
    TopPrincipal.principal t.bounded h.1 (x.request.task.top_size F he) (Available.fromKit s)
      s.service aut h.2.1 R (A x t)

variable (f : Active.Answers F hd q k)

theorem principal_correct (hA : ValidLeaves A (Active.old f)) :
    Correct (principal he s aut A) f := by
  intro x t y hf
  have h := x.request.task.top_input F t x.request.large
  exact TopPrincipal.principal_good t.bounded h.1 (x.request.task.top_size F he)
    (Available.fromKit s) s.service aut h.2.1 R (A x t) y (Active.old f)
    s.correct s.priced (hA x t) hf

theorem principal_priced (hA : PricedLeaves A (Active.old f) u v) :
    Priced (principal he s aut A) f (TopPrincipal.principalWork r u)
      (TopPrincipal.principalCalls r v) := by
  intro x t y
  have h := x.request.task.top_input F t x.request.large
  exact TopPrincipal.principal_priced t.bounded h.1 (x.request.task.top_size F he)
    (Available.fromKit s) s.service aut h.2.1 R (A x t) y (Active.old f) s.priced (hA x t)

end GI.Faithful.Ordinary.Elementary.Completion.Ticket

namespace GI.Faithful.Ordinary.Elementary.Completion.Homogeneous

open GI.Bound GI.Tables

variable {d a b R : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Ordinary.Frame j}
    {c q : Rules} {r : Rates} {u v : Monomial} {ord : Simple.ExceptionalOrder.{0} d a}
    (he : F.Exact) (s : Matching.Kit c q r j a b) (e : ℕ) (h : Fits F hd c ord)
    (aut : Simple.ExceptionalAut.{0} d a) (A : Ticket.Leaves F hd q c.index a R)

def run : Active.Tree F hd q c.index j.Reply :=
  Refined.run he s e h aut (Ticket.principal he s aut A)

variable (f : Active.Answers F hd q c.index)

theorem correct (hA : Ticket.ValidLeaves A (Active.old f))
    (hf : ∀ y ∈ (run he s e h aut A).requests f, y.Good (f y)) :
    j.Good ((run he s e h aut A).run f) :=
  Refined.correct he s e h aut _ f (Ticket.principal_correct he s aut A f hA) hf

theorem product :
    (((run he s e h aut A).requests f).map Active.order).prod ≤ Nat.card F.project.range :=
  Refined.product he s e h aut _ f

theorem count :
    (((run he s e h aut A).requests f).map Active.weight).sum *
        (d+2+Nat.clog 2 (j.single hd).measure)^c.index ≤
      Nat.log 2 (Nat.card F.project.range) :=
  Refined.count he s e h aut _ f

theorem priced (hA : Ticket.PricedLeaves A (Active.old f) u v) :
    (run he s e h aut A).localCost f ≤
      (Refined.work a b e r (TopPrincipal.principalWork r u)).eval (Scales.mk d).F j.measure ∧
    ((run he s e h aut A).requests f).length ≤
      (Refined.visits a r (TopPrincipal.principalCalls r v)).eval (Scales.mk d).P j.measure :=
  Refined.priced he s e h aut _ f (Ticket.principal_priced he s aut A f hA)

end GI.Faithful.Ordinary.Elementary.Completion.Homogeneous
