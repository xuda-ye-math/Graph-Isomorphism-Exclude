module

public import GITheory.Auxiliary.SingleExponential.Components.Demand
public import GIReduce.Auxiliary.SingleExponential.Components.Aggregate.Plan

@[expose] public section

/-!
# Direct prescriptions when the rectangle pays for the corner

Choose the endpoint with proper projection. Each rectangle already
affords its own condition, so its actual source and target witnesses
supply the necessary coset without aggregation.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Aggregate

open GI.Auxiliary.Residue Ideals Covering Module

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W]
    [Finite W] [DecidableEq W] {P R : Family F G W} {V : Submodule F W}
    {x y : W} {d : Hand} {o : Orbit P R} {a : o.Index} {D : Deck G}

open Endpoints

def loss (d : Hand) (o : Orbit P R) (a : o.Index) (x : W) : Prop :=
  match d with
  | .left => left P R x (o.addr a) ≠ ⊤
  | .right => right P R x (o.addr a) ≠ ⊤

theorem nonzero (h : loss d o a x) : o.value x a ≠ 0 := by
  intro e
  have u := Endpoints.zero P R x (o.addr a) e
  cases d
  · exact h u.2
  · exact h u.1

private theorem pass {g : G} {p r : Wˣ} (h : Pass P R x y g p r) (o : Orbit P R)
    (j : o.Index) : Pass P R (o.value x j) (o.value y (o.action.act j g)) g p r := by
  simpa only [Orbit.value,o.carries] using cut_pass h (o.addr j)

variable (d : Hand) (o : Orbit P R) (a : o.Index) (w : Witnesses P R x y)
    (h : loss d o a x)

def directRules : Operators.Leaves (vertex P R d).motion o.action (parent d o) := by
  cases d
  · exact w.onSecond o (w.right_proper o a h)
  · exact w.onFirst o (w.left_proper o a h)

def directLeaves : Demand P R x y d where
  n := o.count
  pos := (Nat.zero_le _).trans_lt a.isLt
  action := o.action
  trans := o.trans
  c := parent d o
  rules := directRules d o a w h
  source u i := by
    cases d
    · exact (w.source_right o i (w.right_proper o a h) u.right).mp ⟨_,pass u o i⟩
    · exact (w.source_left o i (w.left_proper o a h) u.left).mp ⟨_,pass u o i⟩
  target u i := by
    cases d
    · exact (w.target_right o i (w.right_proper o a h) u.right).mp ⟨_,pass u o i⟩
    · exact (w.target_left o i (w.left_proper o a h) u.left).mp ⟨_,pass u o i⟩

theorem direct_paid [Module.Finite F W] (s : ℕ) {m : ℕ} (u : Invariant P R V)
    (hv : finrank F V ≤ m) (e : cost d o a ≤ rank o a V) :
    (directLeaves d o a w h).Paid s m := by
  have t := direct d o a u hv e
  have l := (Nat.le_mul_of_pos_left _ ((Nat.zero_le _).trans_lt a.isLt)).trans t
  have b := t.trans (Nat.le_mul_of_pos_left m (show 0 < 2^(3*s+1) by positivity))
  exact Demand.paid _ a l b

end GI.Auxiliary.SingleExponential.Components.Aggregate
