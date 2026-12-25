module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Height.Routes.Cases

@[expose] public section

/-!
# Correctness of the routed two-stage dialogue

This substitutes all four terminal-or-recursive upper algorithms and
the early row intersection into the two-stage reduction. A proof of
correctness for a callback is needed only if that callback was used
and its own short answers were correct.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Faithful.Inflated

variable {d a k b : ℕ} {j : Internal d} {c : Rules} {r : Tables.Rates}

structure Router (j : Internal d) (a : ℕ) (r : Tables.Rates) (c : Rules) where
  order : ExceptionalOrder.{0} d a
  models : GI.CFSG.Factors
  tables : Tables.Reduction r d
  correct : tables.Correct
  priced : tables.Priced
  resources : Stage.Resources a r c j

variable (F : Frame j) (ht : F.Exact) (hd : 5 ≤ d) (A : AffineSolver d k)
    (ha : A.Priced b) (fee : ℕ) (R : Router j a r c)
    (recursiveCalls : F.Recalls ht hd k c) (f : F.ShortAnswers c)

def routing (q : F.Remaining ht hd k) :=
  routeLayer R.order R.models R.tables R.correct R.priced R.resources recursiveCalls q

def routed : F.ShortProgram c j.Reply :=
  (F.layers ht hd A ha fee).substitute (fun q => (F.routing ht hd R recursiveCalls q).program)

def routedAnswers : F.Services ht hd k :=
  Query.induced (fun q => (F.routing ht hd R recursiveCalls q).program) f

def routedTrace :=
  (F.layers ht hd A ha fee).requests (F.routedAnswers ht hd R recursiveCalls f)

def visited : List (F.Pending ht hd k) :=
  (F.routedTrace ht hd A ha fee R recursiveCalls f).flatMap (fun q => (F.routing ht hd R recursiveCalls q).visits f)

theorem routed_run :
    (F.routed ht hd A ha fee R recursiveCalls).run f =
      (F.layers ht hd A ha fee).run (F.routedAnswers ht hd R recursiveCalls f) :=
  Query.run_substitute _ _ _

theorem routed_requests :
    (F.routed ht hd A ha fee R recursiveCalls).requests f =
      (F.routedTrace ht hd A ha fee R recursiveCalls f).flatMap
        (fun q => (F.routing ht hd R recursiveCalls q).program.requests f) :=
  Query.requests_substitute _ _ _

theorem routed_good
    (hf : ValidShort f (F.routed ht hd A ha fee R recursiveCalls))
    (hr : ∀ p ∈ F.visited ht hd A ha fee R recursiveCalls f,
      ValidShort f (recursiveCalls p) → p.Good ((recursiveCalls p).run f)) :
    j.Good ((F.routed ht hd A ha fee R recursiveCalls).run f) := by
  rw [F.routed_run]
  unfold ValidShort at hf
  rw [F.routed_requests] at hf
  apply F.layers_good
  intro q hq
  exact (F.routing ht hd R recursiveCalls q).valid f
    (fun y hy => hf y (List.mem_flatMap.mpr ⟨q,hq,hy⟩))
    (fun p hp => hr p (List.mem_flatMap.mpr ⟨q,hq,hp⟩))

theorem routed_short :
    Tables.Compact j.degree ((F.routed ht hd A ha fee R recursiveCalls).run f) := by
  rw [F.routed_run]
  exact F.layers_short _ _ _ _ _ _

end GI.Faithful.Ordinary.Frame
