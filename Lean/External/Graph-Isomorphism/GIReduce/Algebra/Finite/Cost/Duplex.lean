module

public import GIReduce.Query.Substitute

@[expose] public section

/-!
# Dialogues using two elementary services

Embedding either service simply tags its requests. The two result
universes may differ, for example in a paired calculation with a
target action on a prime-field coordinate domain.
-/

namespace GI.FiniteAlgebra.Duplex

universe u v w z

variable {Q : Type u} {T : Type w}

def Reply (R : Q → Type v) (S : T → Type z) : Q ⊕ T → Type (max v z)
  | .inl q => ULift.{z} (R q)
  | .inr t => ULift.{v} (S t)

variable {R : Q → Type v} {S : T → Type z} {α β : Type*}

def service (r : ∀ q, R q) (s : ∀ t, S t) : ∀ x, Reply R S x
  | .inl q => ⟨r q⟩
  | .inr t => ⟨s t⟩

def left (p : Query R α) : Query (Reply R S) α :=
  p.substitute fun q => .ask (.inl q) fun z => .done z.down

def right (p : Query S α) : Query (Reply R S) α :=
  p.substitute fun t => .ask (.inr t) fun z => .done z.down

structure Uses (r : ∀ q, R q) (p : Query R α) (x : α) (n : ℕ) : Prop where
  run : p.run r = x
  bound : (p.requests r).length ≤ n

namespace Uses

variable {r : ∀ q, R q} {s : ∀ t, S t} {x : α} {y : β} {a b : ℕ}

theorem left {p : Query R α} (h : Uses r p x a) (s : ∀ t, S t) :
    Uses (service r s) (left p) x a := by
  constructor
  · rw [Duplex.left,Query.run_substitute]
    exact h.run
  · rw [Duplex.left,Query.requests_substitute,List.length_flatMap]
    change ((p.requests r).map (fun _ => 1)).sum ≤ a
    simpa using h.bound

theorem right {p : Query S α} (h : Uses s p x a) (r : ∀ q, R q) :
    Uses (service r s) (right p) x a := by
  constructor
  · rw [Duplex.right,Query.run_substitute]
    exact h.run
  · rw [Duplex.right,Query.requests_substitute,List.length_flatMap]
    change ((p.requests s).map (fun _ => 1)).sum ≤ a
    simpa using h.bound

variable {p : Query R α}

theorem ret (r : ∀ q, R q) (x : α) (n : ℕ) : Uses r (.done x) x n := ⟨rfl,Nat.zero_le _⟩

theorem relax (hp : Uses r p x a) (h : a ≤ b) : Uses r p x b := ⟨hp.run,Nat.le_trans hp.bound h⟩

theorem replace (hp : Uses r p x a) {z : α} (h : x = z) : Uses r p z a :=
  ⟨hp.run.trans h,hp.bound⟩

theorem bind (hp : Uses r p x a) {f : α → Query R β}
    (hf : Uses r (f x) y b) : Uses r (p.bind f) y (a+b) := by
  constructor
  · rw [Query.run_bind,hp.run,hf.run]
  · rw [Query.requests_bind,hp.run,List.length_append]
    exact Nat.add_le_add hp.bound hf.bound

theorem thenRet (hp : Uses r p x a) (f : α → β) :
    Uses r (p.bind fun t => .done (f t)) (f x) a :=
  hp.bind (f := fun t => .done (f t)) (ret _ _ 0)

end Uses
end GI.FiniteAlgebra.Duplex
