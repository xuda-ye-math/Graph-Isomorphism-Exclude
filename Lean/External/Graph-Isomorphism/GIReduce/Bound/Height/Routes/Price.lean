module

public import GIReduce.Bound.Height.Routes.Sums

@[expose] public section

/-!
# Work and external requests of a routed dialogue

The local work pays the three structural dialogues, their elementary
series and one routing budget per request. Each visited callback adds
its own exact cost, with the same multiplicity as the work trace.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Bound GI.Faithful.Inflated GI.Faithful.Ordinary.Elementary

variable {d a k b : ℕ} {j : Internal d} {c : Rules} {r : Tables.Rates}
    (F : Frame j) (ht : F.Exact) (hd : 5 ≤ d) (A : AffineSolver d k)
    (ha : A.Priced b) (fee : ℕ) (R : Router j a r c)
    (recursiveCalls : F.Recalls ht hd k c) (f : F.ShortAnswers c)

def routingWork (b fee a : ℕ) (r : Tables.Rates) :=
  17*fee + (Series.price b).eval (Scales.mk d).F j.measure +
    (Series.price b).eval (Scales.mk d).F ((2*j.degree+2)^5) +
    (7+6*F.taskMass)*(Stage.rowsWork a r).eval (Scales.mk d).F j.measure

def routingCalls (a : ℕ) (r : Tables.Rates) :=
  (7+6*F.taskMass)*(Stage.rowsCalls a r).eval (Scales.mk d).P j.measure

theorem routed_work :
    (F.routed ht hd A ha fee R recursiveCalls).localCost f ≤
      F.routingWork b fee a r +
        ((F.visited ht hd A ha fee R recursiveCalls f).map (fun p => (recursiveCalls p).localCost f)).sum := by
  rw [routed,Query.localCost_substitute,routingWork,add_assoc _ (_ * _)]
  apply Nat.add_le_add (F.layers_cost ht hd A ha fee (F.routedAnswers ht hd R recursiveCalls f))
  refine (Route.price_flat _ _ _ _ (fun q => (F.routing ht hd R recursiveCalls q).work f)).trans ?_
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (F.layers_length ht hd A ha fee (F.routedAnswers ht hd R recursiveCalls f))) _

theorem routed_calls :
    ((F.routed ht hd A ha fee R recursiveCalls).requests f).length ≤
      F.routingCalls a r +
        ((F.visited ht hd A ha fee R recursiveCalls f).map (fun p => ((recursiveCalls p).requests f).length)).sum := by
  rw [F.routed_requests,Route.length_sum]
  refine (Route.price_flat _ _ _ _ (fun q => (F.routing ht hd R recursiveCalls q).calls f)).trans ?_
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (F.layers_length ht hd A ha fee (F.routedAnswers ht hd R recursiveCalls f))) _

end GI.Faithful.Ordinary.Frame
