module

public import Isomorphism.Quartic.Affine.Descent.Result
public import GIMachine.SingleExponential.Affine.Descent.Bounds
public import GIMachine.SingleExponential.Affine.Descent.Machine
public import GIMachine.SingleExponential.Affine.Descent.Problem
public import GIMachine.SingleExponential.Affine.Descent.Recursion
public import GIReduce.Bound.SingleExponential.Inflation.Scale
public import Isomorphism.SingleExponential.Affine.Descent.Dispatch
public import Isomorphism.SingleExponential.Affine.Descent.Routine

@[expose] public section

/-!
# Uniform affine descent from the local procedures
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Vector.Affine GI.Tables Formula
open GI.RAM.QuarticProjection.Inflation.Linear

variable {i : ℕ} (D : ∀ d, Procedures d i)
    (select : SingleExponentialSelects D) (simple : SingleExponentialSimple D)

include select simple

theorem positive_flow_singleExponential : Routine (fun z : Positive i => z.d) (fun z => z.singleExponentialCap)
    (fun z => z.input) (Positive.result D) := by
  have h : Routine (fun z : Positive i => z.d) (fun z => z.singleExponentialCap)
      (fun z => fresh z.input) (Positive.result D) :=
    Effective.compile (A := singleExponentialProgram D) (d := fun z : Positive i => z.d)
    (c := fun z => z.singleExponentialCap) (x := fun z => fresh z.input) (y := Positive.result D)
    (singleExponentialEffective D evaluates select simple) (Positive.singleExponentialTrace D)
  intro α f k
  exact (Flow.word ((Word.bit _ false).append (Restrict.input (fun a => (f a).input)))).seq (h f k)

theorem root_flow_singleExponential : Routine (fun z : Root i => z.d) (fun z => z.singleExponentialCap)
    (fun z => z.input) (Root.result D) := by
  intro α f k
  have test := Root.test f (Restrict.input _)
  refine (Flow.word test).seq (Flow.branch (fun a => (f a).positive) ?_ ?_)
  · let g := fun a : {a // (f a).positive = true} => (f a.val).child a.property
    exact (positive_flow_singleExponential D select simple g k).congr (fun _ => rfl)
      (fun a => ((f a.val).positive_eq D a.property).symm)
  · let g := fun a : {a // (f a).positive = false} => f a.val
    exact Flow.congr (Flow.word (Root.trivial_word g (Restrict.input _)))
      (fun _ => rfl) (fun a => ((f a.val).zero_eq D a.property).symm)

theorem exists_solver_singleExponential (k : ℕ) : Nonempty (SingleExponentialSolver k i D) := by
  obtain ⟨p,f,⟨A,b,hf⟩,run⟩ := Routine.run (root_flow_singleExponential D select simple) k
  refine ⟨⟨p,A,194*b,?_⟩⟩
  intro z hf' s hd hs
  have hn := z.singleExponentialTwo
  have upper : z.singleExponentialCap^193 + 1 ≤ z.singleExponentialCap^194 :=
    Size.add hn le_rfl (Nat.one_le_pow _ _ (by omega))
  have h := run ⟨z,hf'⟩ (z.singleExponentialCap^193) (Nat.le_self_pow (by decide) z.singleExponentialCap) z.input_bound_singleExponential s hd hs
  apply h.mono
  rw [pow_mul]
  exact (hf _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper _))

def singleExponentialSolver (k : ℕ) : SingleExponentialSolver k i D := Classical.choice (exists_solver_singleExponential D select simple k)

end GI.RAM.First.Quartic.Inflation.Affine.Descent
