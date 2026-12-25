module

public import Mathlib.Data.List.Basic

@[expose] public section

/-!
# Finite adaptive requests

Replies may depend on their request and include a proof of correctness.
A dialogue describes a reduction and its accounting. A bit program must
separately realize its transitions and justify each local charge.
-/

namespace GI

universe u v w z

inductive Query {Q : Type u} (Reply : Q → Type v) (α : Type w) : Type (max u v w)
  | done (x : α)
  | charge (fee : Nat) (next : Query Reply α)
  | ask (q : Q) (k : Reply q → Query Reply α)

namespace Query

variable {Q : Type u} {Reply : Q → Type v} {α : Type w} {β : Type z}

def run (service : ∀ q, Reply q) : Query Reply α → α
  | .done a => a
  | .charge _ p => p.run service
  | .ask q k => (k (service q)).run service

def requests (service : ∀ q, Reply q) : Query Reply α → List Q
  | .done _ => []
  | .charge _ p => p.requests service
  | .ask q k => q :: (k (service q)).requests service

def localCost (service : ∀ q, Reply q) : Query Reply α → Nat
  | .done _ => 0
  | .charge fee p => fee + p.localCost service
  | .ask q k => (k (service q)).localCost service

def bind (p : Query Reply α) (f : α → Query Reply β) : Query Reply β :=
  match p with
  | .done a => f a
  | .charge n t => .charge n (t.bind f)
  | .ask q k => .ask q fun a => (k a).bind f

def request (q : Q) : Query Reply (Reply q) := .ask q .done

variable (service : ∀ q, Reply q)

@[simp] theorem run_bind (p : Query Reply α) (f : α → Query Reply β) :
    (p.bind f).run service = (f (p.run service)).run service := by
  induction p <;> simp_all [bind, run]

@[simp] theorem requests_bind (p : Query Reply α) (f : α → Query Reply β) :
    (p.bind f).requests service =
      p.requests service ++ (f (p.run service)).requests service := by
  induction p <;> simp_all [bind, run, requests]

@[simp] theorem localCost_bind (p : Query Reply α) (f : α → Query Reply β) :
    (p.bind f).localCost service =
      p.localCost service + (f (p.run service)).localCost service := by
  induction p <;> simp_all [bind, run, localCost, Nat.add_assoc]

@[simp] theorem run_request (q : Q) : (request q).run service = service q := rfl

@[simp] theorem requests_request (q : Q) : (request q).requests service = [q] := rfl

@[simp] theorem localCost_request (q : Q) : (request q).localCost service = 0 := rfl

end Query
end GI
