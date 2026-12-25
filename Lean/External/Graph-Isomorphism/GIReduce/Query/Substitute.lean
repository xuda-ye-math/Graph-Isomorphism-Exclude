module

public import GIReduce.Query
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

/-!
# Substituting an adaptive service

All sums and lists count repeated requests with multiplicity. The residual
questions of a substituted solver can depend on its previous answers.
-/

namespace GI.Query

universe u v w u' v'

variable {Q : Type u} {Reply : Q → Type v} {α : Type w}
  {R : Type u'} {Response : R → Type v'}

def substitute (resolve : ∀ q, Query Response (Reply q)) :
    Query Reply α → Query Response α
  | .done x => .done x
  | .charge n p => .charge n (p.substitute resolve)
  | .ask q k => (resolve q).bind (fun r => (k r).substitute resolve)

def induced (resolve : ∀ q, Query Response (Reply q))
    (service : ∀ r, Response r) : ∀ q, Reply q :=
  fun q => (resolve q).run service

variable (resolve : ∀ q, Query Response (Reply q)) (service : ∀ r, Response r)

@[simp] theorem run_substitute (p : Query Reply α) :
    (p.substitute resolve).run service = p.run (induced resolve service) := by
  induction p with
  | done => rfl
  | charge _ _ ih => exact ih
  | ask q k ih => rw [substitute, run_bind]; exact ih _

theorem requests_substitute (p : Query Reply α) :
    (p.substitute resolve).requests service =
      (p.requests (induced resolve service)).flatMap (fun q => (resolve q).requests service) := by
  induction p with
  | done => rfl
  | charge _ _ ih => exact ih
  | ask q k ih =>
    rw [substitute, requests_bind, ih, requests, List.flatMap_cons]
    rfl

theorem localCost_substitute (p : Query Reply α) :
    (p.substitute resolve).localCost service =
      p.localCost (induced resolve service) +
      ((p.requests (induced resolve service)).map (fun q => (resolve q).localCost service)).sum := by
  induction p with
  | done => rfl
  | charge _ _ ih =>
    rw [substitute, localCost, ih, localCost, requests, Nat.add_assoc]
  | ask q k ih =>
    rw [substitute, localCost_bind, ih, requests, List.map_cons, List.sum_cons, localCost]
    unfold induced
    omega

/-- Add the cost of the external solver once per issued request. -/
def totalCost (answer : ∀ q, Reply q) (cost : Q → Nat) (p : Query Reply α) : Nat :=
  p.localCost answer + ((p.requests answer).map cost).sum

theorem totalCost_bind {β : Type*} (answer : ∀ q, Reply q) (cost : Q → Nat)
    (p : Query Reply α) (f : α → Query Reply β) :
    (p.bind f).totalCost answer cost =
      p.totalCost answer cost + (f (p.run answer)).totalCost answer cost := by
  simp only [totalCost, localCost_bind, requests_bind, List.map_append, List.sum_append]
  omega

theorem totalCost_substitute (cost : R → Nat) (p : Query Reply α) :
    (p.substitute resolve).totalCost service cost =
      p.totalCost (induced resolve service) (fun q => (resolve q).totalCost service cost) := by
  induction p with
  | done => rfl
  | charge n p ih =>
    simp only [substitute, totalCost, requests, localCost] at ih ⊢
    omega
  | ask q k ih =>
    rw [substitute, totalCost_bind, ih]
    simp only [totalCost, requests, localCost, List.map_cons, List.sum_cons, induced]
    omega

end GI.Query
