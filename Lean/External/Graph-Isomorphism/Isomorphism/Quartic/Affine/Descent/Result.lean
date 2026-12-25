module

public import Isomorphism.Quartic.Affine.Descent.Compile
public import Isomorphism.Quartic.Affine.Descent.Dispatch
public import GIMachine.Quartic.Affine.Descent.Recursion
public import GIMachine.Quartic.Affine.Descent.Zero
public import GIMachine.Quartic.Solvable.Evaluate.Affine

@[expose] public section

/-!
# Uniform affine descent from the local procedures

The hypotheses concern only the decision at one node and the
simple-module leaf. Generator actions are evaluated by the verified
coordinate procedure. The
recursion, short-circuiting, handling of the zero module and the
polynomial bound on the complete program are constructed here.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Vector.Affine GI.Tables Formula
open GI.RAM.QuarticProjection.Inflation.Linear

variable {i : ℕ} (D : ∀ d, Procedures d i)
    (select : Selects D) (simple : Simple D)

include select simple

theorem positive_flow : Routine (fun z : Positive i => z.d) (fun z => z.cap)
    (fun z => z.input) (Positive.result D) := by
  have h : Routine (fun z : Positive i => z.d) (fun z => z.cap)
      (fun z => fresh z.input) (Positive.result D) :=
    Effective.compile (A := program D) (d := fun z : Positive i => z.d)
    (c := fun z => z.cap) (x := fun z => fresh z.input) (y := Positive.result D)
    (effective D evaluates select simple) (Positive.trace D)
  intro α f k
  exact (Flow.word ((Word.bit _ false).append (Restrict.input (fun a => (f a).input)))).seq (h f k)

theorem root_flow : Routine (fun z : Root i => z.d) (fun z => z.cap)
    (fun z => z.input) (Root.result D) := by
  intro α f k
  have test := Root.test f (Restrict.input _)
  refine (Flow.word test).seq (Flow.branch (fun a => (f a).positive) ?_ ?_)
  · let g := fun a : {a // (f a).positive = true} => (f a.val).child a.property
    exact (positive_flow D select simple g k).congr (fun _ => rfl)
      (fun a => ((f a.val).positive_eq D a.property).symm)
  · let g := fun a : {a // (f a).positive = false} => f a.val
    exact Flow.congr (Flow.word (Root.trivial_word g (Restrict.input _)))
      (fun _ => rfl) (fun a => ((f a.val).zero_eq D a.property).symm)

theorem exists_solver (k : ℕ) : Nonempty (Solver k i D) := by
  obtain ⟨p,f,⟨A,b,hf⟩,run⟩ := Routine.run (root_flow D select simple) k
  refine ⟨p,A,194*b,?_⟩
  intro z hf' s hd hs
  have hn := z.two
  have upper : z.cap^193 + 1 ≤ z.cap^194 :=
    Size.add hn le_rfl (Nat.one_le_pow _ _ (by omega))
  have h := run ⟨z,hf'⟩ (z.cap^193) (Nat.le_self_pow (by decide) z.cap) z.input_bound s hd hs
  apply h.mono
  rw [pow_mul]
  exact (hf _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper _))

def solver (k : ℕ) : Solver k i D := Classical.choice (exists_solver D select simple k)

end GI.RAM.First.Quartic.Inflation.Affine.Descent
