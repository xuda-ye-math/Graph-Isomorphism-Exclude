module

public import GIReduce.Query
public import GIReduce.Algebra.Finite.Multiplicative

@[expose] public section

/-!
# Elementary group operations for the multiplicative preimage

A calculation records both the value returned by the dialogue and a
bound on its number of requests. The requests are multiplication or
inversion in the source and target groups, and comparison of target
elements. Integer arithmetic has a separate cost model.
-/

namespace GI.FiniteAlgebra.ScalarProgram

universe u v

inductive Op (G : Type u) (H : Type v)
  | mulLeft (x y : G)
  | invLeft (x : G)
  | mulRight (x y : H)
  | invRight (x : H)
  | equal (x y : H)

variable {G : Type u} {H : Type v}

def Reply : Op G H → Type (max u v)
  | .mulLeft .. | .invLeft .. => ULift.{v} G
  | .mulRight .. | .invRight .. => ULift.{u} H
  | .equal .. => ULift.{max u v} Bool

abbrev Plan (G : Type u) (H : Type v) := Query (Reply (G := G) (H := H))

def sourceMul (x y : G) : Plan G H G := .ask (.mulLeft x y) fun z => .done z.down
def sourceInv (x : G) : Plan G H G := .ask (.invLeft x) fun z => .done z.down
def targetMul (x y : H) : Plan G H H := .ask (.mulRight x y) fun z => .done z.down
def targetInv (x : H) : Plan G H H := .ask (.invRight x) fun z => .done z.down
def equal (x y : H) : Plan G H Bool := .ask (.equal x y) fun z => .done z.down

variable [Group G] [Group H] [DecidableEq H]

def service : ∀ q : Op G H, Reply q
  | .mulLeft x y => ⟨x*y⟩
  | .invLeft x => ⟨x⁻¹⟩
  | .mulRight x y => ⟨x*y⟩
  | .invRight x => ⟨x⁻¹⟩
  | .equal x y => ⟨decide (x = y)⟩

structure Computes {α : Type*} (z : Plan G H α) (x : α) (n : ℕ) : Prop where
  run : z.run service = x
  bound : (z.requests service).length ≤ n

namespace Computes

variable {α β : Type*} {z : Plan G H α} {x : α} {y : β} {a b : ℕ}

theorem done (x : α) : Computes (G := G) (H := H) (.done x) x 0 := ⟨rfl,le_rfl⟩

theorem relax (hz : Computes z x a) (h : a ≤ b) : Computes z x b :=
  ⟨hz.run,hz.bound.trans h⟩

theorem replace (hz : Computes z x a) {w : α} (h : x = w) : Computes z w a :=
  ⟨hz.run.trans h,hz.bound⟩

theorem bind (hz : Computes z x a) {f : α → Plan G H β}
    (hf : Computes (f x) y b) : Computes (z.bind f) y (a+b) := by
  constructor
  · rw [Query.run_bind,hz.run,hf.run]
  · rw [Query.requests_bind,hz.run,List.length_append]
    exact Nat.add_le_add hz.bound hf.bound

theorem source (x y : G) : Computes (H := H) (sourceMul x y) (x*y) 1 := ⟨rfl,le_rfl⟩
theorem target (x y : H) : Computes (G := G) (targetMul x y) (x*y) 1 := ⟨rfl,le_rfl⟩
theorem sourceInv (x : G) : Computes (H := H) (sourceInv x) x⁻¹ 1 := ⟨rfl,le_rfl⟩
theorem targetInv (x : H) : Computes (G := G) (targetInv x) x⁻¹ 1 := ⟨rfl,le_rfl⟩
theorem equal (x y : H) : Computes (G := G) (equal x y) (decide (x = y)) 1 := ⟨rfl,le_rfl⟩

end Computes
end GI.FiniteAlgebra.ScalarProgram
