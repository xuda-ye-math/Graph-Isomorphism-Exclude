module

public import GIReduce.Algebra.Finite.Cost.Action.Dense

@[expose] public section

/-!
# Multiplication on pairs of inverse matrices

The forward and inverse products are formed in opposite orders.
All matrix arithmetic is compiled to scalar requests. Inverting a
unit merely exchanges its displayed matrices.
-/

namespace GI.FiniteAlgebra.ActionProgram.Arithmetic

open Duplex

variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ}

abbrev Square (F : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) F

abbrev Exact (F : Type*) [Field F] [DecidableEq F] :=
  Witness.Reply (service (F := F))

abbrev runExact (F : Type*) [Field F] [DecidableEq F] :=
  Witness.service (service (F := F))

def product (x y : (Square F n)ˣ) : Query (Exact F) (Square F n)ˣ :=
  (Witness.checked _ (times_spec x.val y.val)).bind fun a =>
  (Witness.checked _ (times_spec y.inv x.inv)).bind fun b =>
    .done ⟨a.val,b.val,by rw [a.property,b.property]; exact (x*y).val_inv,
      by rw [a.property,b.property]; exact (x*y).inv_val⟩

def productUnits (n : ℕ) := n*(n*(n*2)) + n*(n*(n*2))

theorem product_spec (x y : (Square F n)ˣ) :
    Uses (runExact F) (product x y) (x*y) (productUnits n) := by
  refine (Witness.checked_spec (times_spec x.val y.val)).bind ?_
  refine (Witness.checked_spec (times_spec y.inv x.inv)).bind (b := 0) ?_
  exact Uses.ret _ _ _

def matchUnits (x y : (Square F n)ˣ) : Query (Exact F) Bool :=
  (Witness.checked _ (same_spec x.val y.val)).bind fun z => .done z.val

theorem matchUnits_spec (x y : (Square F n)ˣ) :
    Uses (runExact F) (matchUnits x y) (decide (x=y)) (n*n) := by
  refine ((Witness.checked_spec (same_spec x.val y.val)).thenRet
    (fun z => z.val)).replace ?_
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq,Units.val_injective.eq_iff]

end GI.FiniteAlgebra.ActionProgram.Arithmetic
