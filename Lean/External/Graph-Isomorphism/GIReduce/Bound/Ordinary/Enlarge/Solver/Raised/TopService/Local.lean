module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.TopService.Tables

@[expose] public section

/-!
# The local affine algorithm with confined index

Only the last restriction reached by the chain needs a coordinate
engine. Both compatible tables use their own packet bound. The
nonprincipal branch uses just the smaller of these two allowances.
-/

open scoped GI.Vector.Affine.Job.Seed.DirectTables

namespace GI.Faithful.Ordinary.Frame.Raised.TopService

open GI.Bound GI.Tables GI.Faithful.Ordinary.Elementary
open GI.Faithful.Ordinary.Elementary.Completion GI.Faithful.Ordinary.TopPrincipal
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d a k L : ℕ} {j : Internal d} {F : Frame j} {hd : 5 ≤ d}
    {r : Rates} {m : Monomial}

def localRules (r : Rates) (a : ℕ) (m : Monomial) : Rules where
  prices := ⟨EquationTop.work a r (Fourth.work r a m),
    EquationTop.calls r (Fourth.calls r a),
    (Matching.bits r Available.extent).plus (Matching.bits r (Matching.extent a))⟩
  ambient := ⟨0,0⟩
  base := (Matching.base r Available.extent).plus (Matching.base r (Matching.extent a))
  index := 0

theorem support (r : Rates) (a : ℕ) (m : Monomial) (j : Internal d) :
    Matching.Support (localRules r a m) r Available.extent j ∧
    Matching.Support (localRules r a m) r (Matching.extent a) j := by
  have h := Monomial.plus_eval (Matching.bits r Available.extent)
    (Matching.bits r (Matching.extent a)) (Scales.mk d).P_pos ((by decide : 2 ≤ 16).trans j.min_measure)
  have g := Monomial.plus_eval (Matching.base r Available.extent)
    (Matching.base r (Matching.extent a)) (Scales.mk d).P_pos (Frame.log_pos j)
  exact ⟨⟨(Nat.le_add_right _ _).trans h, (Nat.le_add_right _ _).trans g⟩,
    ⟨(Nat.le_add_left _ _).trans h, (Nat.le_add_left _ _).trans g⟩⟩

variable (he : F.Exact) (T : Tables.Reduction r d) (aut : Simple.ExceptionalAut.{0} d a)
    (A : Ticket.ReachedPlans F hd k aut L m) (x : Call F hd k) (t : Ticket.Top x)

noncomputable def onChild (hn : 0 < t.frame.dimension) :
    Last F (localRules r a m) (Ticket.lastChain aut L x t hn).last :=
  let C := (Ticket.lastChain aut L x t hn).last
  let h := x.request.task.top_input F t x.request.large
  Fourth.run (C.group_bound t.bounded) (C.bounds h.1) (Ticket.child_dimension x t C)
    (C.order_bound.trans (x.request.task.top_size F he)) C.simple
    (support r a m j).2 T (A x t hn)

noncomputable def linear (y : t.frame.VectorPair) : F.ShortProgram (localRules r a m) t.frame.Raw :=
  let h := x.request.task.top_input F t x.request.large
  principalAt t.bounded h.1 (x.request.task.top_size F he) (support r a m j).1 T
    aut h.2.1 L y (onChild he T aut A x t y.positive)

noncomputable def affine : F.ShortProgram (localRules r a m) t.frame.Raw :=
  let h := x.request.task.top_input F t x.request.large
  Available.simple t.bounded h.1 (x.request.task.top_size F he) (support r a m j).1
    T aut h.2.1 (linear he T aut A x t) t.job

theorem confined : Confined (affine he T aut A x t) := by
  let h := x.request.task.top_input F t x.request.large
  have ht := x.request.task.top_size F he
  apply Confined.simple T t.bounded h.1 ht (support r a m j).1 aut h.2.1 _ _ t.job
  intro y
  apply Confined.principal T t.bounded h.1 ht (support r a m j).1 aut h.2.1 L y
    (onChild he T aut A x t y.positive)
  let C := (Ticket.lastChain aut L x t y.positive).last
  exact fun z => Confined.coordinate T (C.group_bound t.bounded) (C.bounds h.1)
    (C.order_bound.trans ht) C.simple (Ticket.child_dimension x t C)
    (support r a m j).2 (A x t y.positive) z

variable (f : F.ShortAnswers (localRules r a m)) (hT : T.Correct) (hp : T.Priced)

include hT hp in
theorem affine_valid (hf : ValidShort f (affine he T aut A x t)) :
    t.job.Good ((affine he T aut A x t).run f) := by
  let h := x.request.task.top_input F t x.request.large
  have ht := x.request.task.top_size F he
  apply Available.simple_good t.bounded h.1 ht (support r a m j).1 T aut h.2.1
    (linear he T aut A x t) t.job f hT hp _ hf
  intro y hy
  let C := (Ticket.lastChain aut L x t y.positive).last
  apply principal_good_of_reached t.bounded h.1 ht (support r a m j).1 T aut h.2.1 L y
    (onChild he T aut A x t y.positive) f hT hp _ hy
  exact fun z => Fourth.correct (C.group_bound t.bounded) (C.bounds h.1)
    (Ticket.child_dimension x t C) (C.order_bound.trans ht) C.simple
    (support r a m j).2 T (A x t y.positive) z f hT hp

include hp in
theorem affine_priced :
    (affine he T aut A x t).localCost f ≤
      (localRules r a m).prices.work.eval (Scales.mk d).F j.measure ∧
    ((affine he T aut A x t).requests f).length ≤
      (localRules r a m).prices.calls.eval (Scales.mk d).P j.measure := by
  let h := x.request.task.top_input F t x.request.large
  have ht := x.request.task.top_size F he
  apply Available.simple_priced (u := principalWork r (Fourth.work r a m))
    (v := principalCalls r (Fourth.calls r a)) t.bounded h.1 ht (support r a m j).1
    T aut h.2.1 (linear he T aut A x t) t.job f hp
  intro y
  let C := (Ticket.lastChain aut L x t y.positive).last
  apply principal_priced_of_reached t.bounded h.1 ht (support r a m j).1 T aut h.2.1 L y
    (onChild he T aut A x t y.positive) f hp
  exact fun z => Fourth.priced (C.group_bound t.bounded) (C.bounds h.1)
    (Ticket.child_dimension x t C) (C.order_bound.trans ht) C.simple
    (support r a m j).2 T (A x t y.positive) z f hp le_rfl

noncomputable def equations (hT : T.Correct) (hp : T.Priced) :
    F.EquationTop hd k (localRules r a m)
      (localRules r a m).prices.work (localRules r a m).prices.calls where
  run := affine he T aut A
  valid x t f := affine_valid he T aut A x t f hT hp
  priced x t f := affine_priced he T aut A x t f hp

end GI.Faithful.Ordinary.Frame.Raised.TopService
