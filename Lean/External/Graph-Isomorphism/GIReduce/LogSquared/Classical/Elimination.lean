module

public import GIReduce.LogSquared.Classical.Requests
public import GITheory.LogSquared.Classical.Seeds

@[expose] public section

/-!
# A query bound for one scalar constraint

A test evaluates a form and checks for zero. A row operation evaluates
the form twice, inverts the nonzero pivot value, scales twice and subtracts.
The charge is for these two types of query, before encoding and bit costs.
-/

namespace GI.LogSquared.Classical.Twist.Data.Elimination
open Module Natural
universe u

variable {E : Type} [Field E] {V : Type u} [AddCommGroup V] [Module E V]

inductive Op (E : Type) [Field E] (V : Type u) [AddCommGroup V] [Module E V]
  | test (f : Dual E V) (x : V)
  | row (f : Dual E V) (x y : V)

def Reply : Op E V → Type u
  | .test .. => ULift.{u} Bool
  | .row .. => V

abbrev Plan (E : Type) [Field E] (V : Type u) [AddCommGroup V] [Module E V] :=
  Query (Reply (E := E) (V := V))

variable [DecidableEq E]

def service : ∀ q : Op E V, Reply q
  | .test f x => ⟨decide (f x ≠ 0)⟩
  | .row f x y => removeAt f x y

def find (f : Dual E V) : List V → Plan E V (Option V)
  | [] => .done none
  | x :: s => .ask (.test f x) fun b => if b.down then .done (some x) else find f s

def applyRow (f : Dual E V) (x y : V) : Plan E V V := .ask (.row f x y) .done

def reduce (f : Dual E V) (s : List V) : Plan E V (List V) :=
  (find f s).bind fun
    | none => .done s
    | some x => Counted.collect (applyRow f x) s

theorem find_spec (f : Dual E V) (s : List V) :
    Counted service (find f s) (pivot f s) s.length := by
  induction s with
  | nil => exact Counted.ret _ _ _
  | cons x s ih =>
    let read : Plan E V (ULift.{u} Bool) := .ask (.test f x) .done
    have hc : Counted service read (ULift.up (decide (f x ≠ 0))) 1 := ⟨rfl,le_rfl⟩
    rw [List.length_cons,Nat.add_comm]
    refine hc.bind (f := fun b => if b.down then .done (some x) else find f s) ?_
    by_cases h : f x = 0
    · simpa [pivot,h] using ih
    simpa [pivot,h] using Counted.ret (service (E := E)) (some x) s.length

theorem rows_spec (f : Dual E V) (x : V) (s : List V) :
    Counted service (Counted.collect (applyRow f x) s) (s.map (removeAt f x)) s.length := by
  simpa only [Nat.mul_one] using Counted.collect_spec
    (svc := service) (f := applyRow f x) (g := removeAt f x) (a := 1)
    (fun _ => ⟨rfl,le_rfl⟩) s

theorem reduce_spec (f : Dual E V) (s : List V) :
    Counted service (reduce f s) (cut f s) (2*s.length) := by
  rw [reduce,two_mul]
  refine (find_spec f s).bind ?_
  unfold cut
  cases pivot f s with
  | none => exact Counted.ret _ _ _
  | some x => exact rows_spec f x s

end GI.LogSquared.Classical.Twist.Data.Elimination
