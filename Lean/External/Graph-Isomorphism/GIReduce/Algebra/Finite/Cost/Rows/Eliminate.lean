module

public import GIReduce.Algebra.Finite.Cost.Rows.Pivot
public import GIReduce.Algebra.Finite.RowBasis

@[expose] public section

/-!
# Request counts for solving kernels and extracting bases

A projection takes at most five operations per row plus three for the
pivot. The echelon algorithm makes a second pivot scan to save an
independent row. This costs at most another two operations per row.
-/

namespace GI.FiniteAlgebra.RowProgram

variable {K V : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]

def kernel (xs : List V) : List (V → K) → Plan K V (List V)
  | [] => .done xs
  | f :: fs => (project f xs).bind fun ys => kernel ys fs

def extract (xs : List V) : List (V →ₗ[K] K) → Plan K V (List V)
  | [] => .done []
  | f :: fs =>
    (project f xs).bind fun ys =>
    (extract ys fs).bind fun zs =>
    (pivot f xs).bind fun
    | none => .done zs
    | some x => .done (x :: zs)

variable (xs : List V) (fs : List (V → K)) (cs : List (V →ₗ[K] K))

theorem kernel_run : (kernel xs fs).run service = kernelRows xs fs := by
  induction fs generalizing xs with
  | nil => rfl
  | cons f fs ih => rw [kernel,Query.run_bind,project_run,ih,kernelRows]

theorem kernel_units : units (kernel xs fs) ≤ (5*xs.length+3)*fs.length := by
  induction fs generalizing xs with
  | nil => simp [kernel,units,Query.requests]
  | cons f fs ih =>
    rw [kernel,units_bind,project_run,List.length_cons,Nat.mul_succ,add_comm]
    refine Nat.add_le_add ?_ (project_units f xs)
    simpa only [projectRows_length] using ih (projectRows f xs)

theorem extract_run : (extract xs cs).run service = echelon xs cs := by
  induction cs generalizing xs with
  | nil => rfl
  | cons c cs ih =>
    rw [extract,Query.run_bind,Query.run_bind,Query.run_bind,pivot_run,project_run,ih,echelon]
    cases xs.find? (fun x => decide (c x ≠ 0)) <;> rfl

theorem extract_units : units (extract xs cs) ≤ (7*xs.length+3)*cs.length := by
  induction cs generalizing xs with
  | nil => simp [extract,units,Query.requests]
  | cons c cs ih =>
    rw [extract,units_bind,units_bind,units_bind,project_run,List.length_cons,Nat.mul_succ]
    have h := ih (projectRows c xs)
    rw [projectRows_length] at h
    have h₀ := project_units c xs
    have h₁ := pivot_units c xs
    split <;> simp only [show ∀ v : List V,
      units (Query.done (Reply := Reply (K := K)) v : Plan K V (List V)) = 0 from fun _ => rfl] <;> omega

end GI.FiniteAlgebra.RowProgram
