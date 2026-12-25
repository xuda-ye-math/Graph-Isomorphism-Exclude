module

public import GIReduce.Query
public import GITheory.Group.Sift.Transport

@[expose] public section

/-!
# Elementary operation dialogues for permutation sifting

Only multiplication, inversion, action at a point, and comparisons of
points or group elements use the service. Each operation costs one
request. The stored representations and bit costs remain separate.
-/

namespace GI.FiniteAlgebra.PermutationProgram

universe u v

inductive Op (G : Type u) (X : Type v)
  | mul (g h : G)
  | inv (g : G)
  | act (x : X) (g : G)
  | same (x y : X)
  | equal (g h : G)

variable {G : Type u} {X : Type v}

def Reply : Op G X → Type (max u v)
  | .mul .. | .inv .. => ULift.{v} G
  | .act .. => ULift.{u} X
  | .same .. | .equal .. => ULift.{max u v} Bool

abbrev Plan (G : Type u) (X : Type v) := Query (Reply (G := G) (X := X))

def mul (g h : G) : Plan G X G := .ask (.mul g h) fun z => .done z.down
def inv (g : G) : Plan G X G := .ask (.inv g) fun z => .done z.down
def act (x : X) (g : G) : Plan G X X := .ask (.act x g) fun z => .done z.down
def same (x y : X) : Plan G X Bool := .ask (.same x y) fun z => .done z.down
def equal (g h : G) : Plan G X Bool := .ask (.equal g h) fun z => .done z.down

variable [Group G] [DecidableEq G] [DecidableEq X] (ρ : RightAction G X)

def service : ∀ q : Op G X, Reply q
  | .mul g h => ⟨g*h⟩
  | .inv g => ⟨g⁻¹⟩
  | .act x g => ⟨ρ.act x g⟩
  | .same x y => ⟨decide (x = y)⟩
  | .equal g h => ⟨decide (g = h)⟩

structure Computes {α : Type*} (z : Plan G X α) (x : α) (n : ℕ) : Prop where
  run : z.run (service ρ) = x
  bound : (z.requests (service ρ)).length ≤ n

namespace Computes

variable {α β : Type*} {z : Plan G X α} {x : α} {y : β} {a b : ℕ}

theorem done (x : α) : Computes ρ (.done x) x 0 := ⟨rfl,le_rfl⟩
theorem ret (x : α) (n : ℕ) : Computes ρ (.done x) x n := ⟨rfl,Nat.zero_le _⟩
theorem mul (x y : G) : Computes ρ (mul x y) (x*y) 1 := ⟨rfl,le_rfl⟩
theorem inv (x : G) : Computes ρ (inv x) x⁻¹ 1 := ⟨rfl,le_rfl⟩
theorem act (x : X) (g : G) : Computes ρ (act x g) (ρ.act x g) 1 := ⟨rfl,le_rfl⟩
theorem same (x y : X) : Computes ρ (same x y) (decide (x = y)) 1 := ⟨rfl,le_rfl⟩
theorem equal (g h : G) : Computes ρ (equal g h) (decide (g = h)) 1 := ⟨rfl,le_rfl⟩

variable {ρ}

theorem relax (hz : Computes ρ z x a) (h : a ≤ b) : Computes ρ z x b :=
  ⟨hz.run,hz.bound.trans h⟩

theorem replace (hz : Computes ρ z x a) {w : α} (h : x = w) : Computes ρ z w a :=
  ⟨hz.run.trans h,hz.bound⟩

theorem bind (hz : Computes ρ z x a) {f : α → Plan G X β}
    (hf : Computes ρ (f x) y b) : Computes ρ (z.bind f) y (a+b) := by
  constructor
  · rw [Query.run_bind,hz.run,hf.run]
  · rw [Query.requests_bind,hz.run,List.length_append]
    exact Nat.add_le_add hz.bound hf.bound

theorem thenRet (hz : Computes ρ z x a) (f : α → β) :
    Computes ρ (z.bind fun t => .done (f t)) (f x) a :=
  hz.bind (f := fun t => .done (f t)) (done _ _)

end Computes
end GI.FiniteAlgebra.PermutationProgram
