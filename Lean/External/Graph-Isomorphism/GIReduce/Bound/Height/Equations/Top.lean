module

public import GIReduce.Bound.Height.Equations.Active

@[expose] public section

/-!
# Elementary requests confined to the top

The top algorithm runs the simple affine solver. Nonprincipal jobs
are answered by its compatible table. Principal jobs use the sequence
of homogeneous restrictions, with only the final homogeneous vector
service supplied separately.
-/

open scoped GI.Vector.Affine.Job.Seed.DirectTables

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Bound GI.Tables GI.Faithful.Ordinary.Elementary
open GI.Faithful.Ordinary.Elementary.Completion
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d a b k n : ℕ} {j : Internal d} {F : Frame j} {hd : 5 ≤ d}
    {c q : Rules} {r : Rates} {u v : Monomial}

structure EquationTop (F : Frame j) (hd : 5 ≤ d) (k : ℕ) (q : Rules) (u v : Monomial) where
  run : ∀ x : Call F hd k, ∀ t : Ticket.Top x, F.ShortProgram q t.frame.Raw
  valid : ∀ x t f, ValidShort f (run x t) → t.job.Good ((run x t).run f)
  priced : ∀ x t f, (run x t).localCost f ≤ u.eval (Scales.mk d).F j.measure ∧
    ((run x t).requests f).length ≤ v.eval (Scales.mk d).P j.measure

namespace EquationTop

def work (a : ℕ) (r : Rates) (u : Monomial) :=
  Ticket.work a r (TopPrincipal.principalWork r u)

def calls (r : Rates) (v : Monomial) :=
  Ticket.calls r (TopPrincipal.principalCalls r v)

variable (he : F.Exact) (s : Matching.Kit c q r j a b)
    (aut : Simple.ExceptionalAut.{0} d a) (A : Ticket.Leaves F hd q k a n)

def simple (x : Call F hd k) (t : Ticket.Top x) : F.ShortProgram q t.frame.Raw :=
  let h := x.request.task.top_input F t x.request.large
  Available.simple t.bounded h.1 (x.request.task.top_size F he) (Available.fromKit s)
    s.service aut h.2.1 (Ticket.principal he s aut A x t) t.job

def ofLeaves (hA : ∀ f, Ticket.ValidLeaves A f)
    (hp : ∀ f, Ticket.PricedLeaves A f u v) :
    EquationTop F hd k q (work a r u) (calls r v) where
  run := simple he s aut A
  valid x t f hf := by
    have h := x.request.task.top_input F t x.request.large
    apply Available.simple_good t.bounded h.1 (x.request.task.top_size F he)
      (Available.fromKit s) s.service aut h.2.1 (Ticket.principal he s aut A x t) t.job f
      s.correct s.priced _ hf
    intro y hy
    exact TopPrincipal.principal_good t.bounded h.1 (x.request.task.top_size F he)
      (Available.fromKit s) s.service aut h.2.1 n (A x t) y f
      s.correct s.priced (hA f x t) hy
  priced x t f := by
    have h := x.request.task.top_input F t x.request.large
    apply Available.simple_priced (u := TopPrincipal.principalWork r u)
      (v := TopPrincipal.principalCalls r v) t.bounded h.1 (x.request.task.top_size F he)
      (Available.fromKit s) s.service aut h.2.1 (Ticket.principal he s aut A x t) t.job f s.priced
    intro y
    exact TopPrincipal.principal_priced t.bounded h.1 (x.request.task.top_size F he)
      (Available.fromKit s) s.service aut h.2.1 n (A x t) y f s.priced (hp f x t)

end EquationTop

end GI.Faithful.Ordinary.Frame
