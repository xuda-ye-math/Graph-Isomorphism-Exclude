module

public import GIReduce.Algebra.Finite.Cost.Action.Arithmetic

@[expose] public section

/-!
# Entrywise costs for dense matrices

Every dot product starts at zero, so we charge an addition even
for the first entry. Comparison tests every entry independently.
-/

namespace GI.FiniteAlgebra.ActionProgram.Arithmetic

open Duplex

variable {F : Type*} [Field F] [DecidableEq F] {n m k : ℕ}

def vector (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) :
    Plan F (Fin m → F) := table fun i => dot (M i) v

theorem vector_spec (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) :
    Uses service (vector M v) (M.mulVec v) (m*(n*2)) :=
  table_spec fun i => dot_spec (M i) v

def times (M : Matrix (Fin m) (Fin n) F) (N : Matrix (Fin n) (Fin k) F) :
    Plan F (Matrix (Fin m) (Fin k) F) :=
  (table fun i => table fun j => dot (M i) (fun a => N a j)).bind
    fun rows => .done (Matrix.of rows)

theorem times_spec (M : Matrix (Fin m) (Fin n) F) (N : Matrix (Fin n) (Fin k) F) :
    Uses service (times M N) (M*N) (m*(k*(n*2))) :=
  (table_spec (fun i => table_spec (fun j => dot_spec (M i) (fun a => N a j)))).thenRet
    (fun rows => Matrix.of rows)

def same (M N : Matrix (Fin m) (Fin n) F) : Plan F Bool :=
  (table fun i => table fun j => equal (M i j) (N i j)).bind fun flags =>
    .done (decide (∀ i j, flags i j = true))

theorem same_spec (M N : Matrix (Fin m) (Fin n) F) :
    Uses service (same M N) (decide (M=N)) (m*n) := by
  refine (table_spec (fun i => table_spec (fun j => equal_spec (M i j) (N i j)))).relax
    (show m*(n*1) ≤ m*n by simp) |>.bind (b := 0) ?_
  refine (Uses.ret _ _ _).replace ?_
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq,Matrix.ext_iff]

end GI.FiniteAlgebra.ActionProgram.Arithmetic
