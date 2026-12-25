module

public import GIReduce.Algebra.Finite.Cost.Rows.Eliminate
public import GIReduce.Algebra.Finite.Quotient

@[expose] public section

/-!
# The cost of evaluating a quotient representative

Execute each elimination step on the original row list and strip its
pivot also from the input vector. This makes the cost of a composed
probe on a quotient explicit.
-/

namespace GI.FiniteAlgebra.RowProgram

variable {K V : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]

def strip (c : V →ₗ[K] K) (xs : List V) (z : V) : Plan K V V :=
  (pivot c xs).bind fun
    | none => .done z
    | some y =>
      .ask (.probe c y) fun a =>
      .ask (.inv a.down) fun b =>
      .ask (.scale b.down y) fun v =>
      .ask (.probe c z) fun d =>
      .ask (.scale d.down v.down) fun w =>
      .ask (.sub z w.down) fun t => .done t.down

def normalize (xs : List V) (z : V) : List (V →ₗ[K] K) → Plan K V V
  | [] => .done z
  | c :: cs =>
    (project c xs).bind fun ys =>
    (strip c xs z).bind fun t => normalize ys t cs

variable (c : V →ₗ[K] K) (xs : List V) (z : V) (cs : List (V →ₗ[K] K))

theorem strip_run : (strip c xs z).run service = stripPivot c xs z := by
  rw [strip,Query.run_bind,pivot_run,stripPivot]
  cases xs.find? (fun x => decide (c x ≠ 0)) <;> rfl

theorem strip_units : units (strip c xs z) ≤ 2*xs.length + 6 := by
  rw [strip,units_bind]
  refine Nat.add_le_add (pivot_units c xs) ?_
  split
  · exact Nat.zero_le _
  · exact le_rfl

theorem normalize_run : (normalize xs z cs).run service = reduceRows xs cs z := by
  induction cs generalizing xs z with
  | nil => rfl
  | cons f fs ih =>
    rw [normalize,Query.run_bind,Query.run_bind,project_run,strip_run,ih,reduceRows]
    rfl

theorem normalize_units : units (normalize xs z cs) ≤ (7*xs.length+9)*cs.length := by
  induction cs generalizing xs z with
  | nil => rw [List.length_nil,Nat.mul_zero]; exact le_rfl
  | cons f fs ih =>
    rw [normalize,units_bind,units_bind,project_run,List.length_cons,Nat.mul_succ]
    have h := ih (projectRows f xs) ((strip f xs z).run service)
    rw [projectRows_length] at h
    have h₀ := project_units f xs
    have h₁ := strip_units f xs z
    omega

end GI.FiniteAlgebra.RowProgram
