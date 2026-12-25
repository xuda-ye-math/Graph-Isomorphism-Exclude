module

public import GIReduce.Algebra.Finite.Cost.Action.Witness
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
# Scalar operations for materialized matrices

Tabulate all entries of a vector and compute a dot product by a
sequence of scalar multiplications and additions.
-/

namespace GI.FiniteAlgebra.ActionProgram.Arithmetic

open Duplex

universe u
inductive Op (F : Type u)
  | add (a b : F)
  | mul (a b : F)
  | equal (a b : F)

variable {F : Type u}

def Reply : Op F → Type u
  | .equal .. => ULift.{u} Bool
  | _ => F

abbrev Plan (F : Type u) := Query (Reply (F := F))

def add (a b : F) : Plan F F := .ask (.add a b) .done
def mul (a b : F) : Plan F F := .ask (.mul a b) .done
def equal (a b : F) : Plan F Bool := .ask (.equal a b) fun t => .done t.down

def table {α : Type*} : ∀ {n : ℕ}, (Fin n → Plan F α) → Plan F (Fin n → α)
  | 0,_ => .done Fin.elim0
  | _+1,f => (f 0).bind fun x => (table fun i => f i.succ).bind fun xs =>
    .done (Fin.cases x xs)

variable [Field F] [DecidableEq F]

def service : ∀ q : Op F, Reply q
  | .add a b => a+b
  | .mul a b => a*b
  | .equal a b => ⟨decide (a=b)⟩

theorem add_spec (a b : F) : Uses service (add a b) (a+b) 1 := ⟨rfl,le_rfl⟩
theorem mul_spec (a b : F) : Uses service (mul a b) (a*b) 1 := ⟨rfl,le_rfl⟩
theorem equal_spec (a b : F) : Uses service (equal a b) (decide (a=b)) 1 := ⟨rfl,le_rfl⟩

theorem table_spec {α : Type*} {n k : ℕ} {f : Fin n → Plan F α} {x : Fin n → α}
    (h : ∀ i, Uses service (f i) (x i) k) :
    Uses service (table f) x (n*k) := by
  induction n with
  | zero =>
    exact (Uses.ret _ _ _).replace (funext fun i => Fin.elim0 i)
  | succ n ih =>
    rw [table,Nat.succ_mul,Nat.add_comm (n*k)]
    refine (h 0).bind ?_
    refine ((ih (f := fun i => f i.succ) (x := fun i => x i.succ)
      (fun i => h i.succ)).thenRet (fun y => (Fin.cases (x 0) y : Fin (n+1) → α))).replace
      ?_
    funext i
    cases i using Fin.cases <;> rfl

def dot : ∀ {n : ℕ}, (Fin n → F) → (Fin n → F) → Plan F F
  | 0,_,_ => .done 0
  | _+1,x,y => (mul (x 0) (y 0)).bind fun a =>
    (dot (fun i => x i.succ) (fun i => y i.succ)).bind fun b => add a b

theorem dot_spec {n : ℕ} (x y : Fin n → F) :
    Uses service (dot x y) (x ⬝ᵥ y) (n*2) := by
  induction n with
  | zero =>
    rw [dotProduct,Fin.sum_univ_zero]
    exact Uses.ret _ _ _
  | succ n ih =>
    rw [dotProduct,Fin.sum_univ_succ,dot,Nat.succ_mul,show n*2+2 = 1+(n*2+1) by omega]
    refine (mul_spec _ _).bind ?_
    refine (ih _ _).bind ?_
    exact add_spec _ _

end GI.FiniteAlgebra.ActionProgram.Arithmetic
