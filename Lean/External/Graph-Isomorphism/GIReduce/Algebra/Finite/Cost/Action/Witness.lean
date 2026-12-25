module

public import GIReduce.Algebra.Finite.Cost.Duplex

@[expose] public section

/-!
# Carrying exact replies through a dialogue

When a product matrix must be packaged as a unit, the inverse
equations are proof data. Attach the equality witness to each
primitive reply and propagate it through the program. This does
not change the request list or the charged local cost.
-/

namespace GI.FiniteAlgebra.ActionProgram.Witness

open Duplex

variable {Q : Type*} {R : Q → Type*} {α : Type*} (σ : ∀ q, R q)

def Reply (q : Q) := {r : R q // r = σ q}

def service (q : Q) : Reply σ q := ⟨σ q,rfl⟩

def attach : (p : Query R α) → Query (Reply σ) {x : α // x = p.run σ}
  | .done x => .done ⟨x,rfl⟩
  | .charge n p => .charge n (attach p)
  | .ask q k => .ask q fun y =>
    (attach (k y.val)).bind fun z =>
      .done ⟨z.val,z.property.trans (congrArg (fun a => (k a).run σ) y.property)⟩

theorem requests (p : Query R α) :
    (attach σ p).requests (service σ) = p.requests σ := by
  induction p with
  | done => rfl
  | charge _ p ih => exact ih
  | ask q k ih => simp only [attach,Query.requests,Query.requests_bind,List.append_nil,service,ih]

theorem localCost (p : Query R α) :
    (attach σ p).localCost (service σ) = p.localCost σ := by
  induction p with
  | done => rfl
  | charge n p ih => exact congrArg (n + ·) ih
  | ask q k ih => simp only [attach,Query.localCost,Query.localCost_bind,Nat.add_zero,service,ih]

variable {σ} {p : Query R α} {x : α} {n : ℕ}

def checked (p : Query R α) (h : Uses σ p x n) : Query (Reply σ) {z : α // z = x} :=
  (attach σ p).bind fun y => .done ⟨y.val,y.property.trans h.run⟩

theorem checked_spec (h : Uses σ p x n) :
    Uses (service σ) (checked p h) ⟨x,rfl⟩ n := by
  constructor
  · exact Subtype.ext ((checked p h).run (service σ)).property
  · rw [checked,Query.requests_bind,requests,Query.requests,List.append_nil]
    exact h.bound

end GI.FiniteAlgebra.ActionProgram.Witness
