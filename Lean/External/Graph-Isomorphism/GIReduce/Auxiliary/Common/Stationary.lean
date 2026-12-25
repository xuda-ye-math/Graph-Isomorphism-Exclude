module

public import GIReduce.Auxiliary.Common.Driver

@[expose] public section

/-!
# A fixed number of iterations for the common-algebra driver

Keep the last balanced record on every exit, including a proper
projection. Re-read the decision on that record after the clock
expires. No family of recursive requests is sent during the loop.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.Common.Regular.Record

open Module GI.Auxiliary.Projection GI.FiniteAlgebra

variable {F V M G H : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Ring M] [Algebra F M] [Finite M] [Group G] [Group H] {R : Regular F V M}
    {A : Side F G V} {B : Side F H V} {n t : ℕ}
    {f : R.Endpoint A n t} {g : R.flip.Endpoint B n t} {T : Set (G × H)}
    {Z : Type*} (visit : Visit f g T Z)

def nextBalanced (r : Ready f g T) : Ready f g T :=
  match visit r with
  | .inr (.smaller y _) => y
  | _ => r

def decision (r : Ready f g T) :
    Option (Exit (A := A) (B := B) (R := R) (n := n) T Z) :=
  match visit r with
  | .inl z => some (.done z)
  | .inr (.empty h) => some (.empty h)
  | .inr (.proper e) => some (.proper e)
  | .inr (.smaller _ _) => none

theorem smaller_decision {r y : Ready f g T} {lt : y.1 < r.1}
    (step : visit r = .inr (.smaller y lt)) :
    nextBalanced visit r = y ∧ decision visit r = none := by
  constructor
  · rw [nextBalanced,step]
  · rw [decision,step]

theorem done_decision {r : Ready f g T} {z : Z}
    (step : visit r = .inl z) :
    nextBalanced visit r = r ∧ decision visit r = some (.done z) := by
  constructor
  · rw [nextBalanced,step]
  · rw [decision,step]

theorem empty_decision {r : Ready f g T} {he : T = ∅}
    (step : visit r = .inr (.empty he)) :
    nextBalanced visit r = r ∧ decision visit r = some (.empty he) := by
  constructor
  · rw [nextBalanced,step]
  · rw [decision,step]

theorem proper_decision {r : Ready f g T} {bad : Failure A B R.x T n}
    (step : visit r = .inr (.proper bad)) :
    nextBalanced visit r = r ∧ decision visit r = some (.proper bad) := by
  constructor
  · rw [nextBalanced,step]
  · rw [decision,step]

variable [Module.Finite F M]

theorem stopped (k : ℕ) (r : Ready f g T) (hk : finrank F r.1 ≤ k) :
    decision visit ((nextBalanced visit)^[k] r) = some (walk visit k r hk).output := by
  induction k using Nat.strong_induction_on generalizing r with
  | ind k ih =>
    rw [walk]
    cases step : visit r with
    | inl z =>
      have e : nextBalanced visit r = r := by rw [nextBalanced,step]
      rw [Function.iterate_fixed e,decision,step]
    | inr y =>
      cases y with
      | empty h =>
        have e : nextBalanced visit r = r := by rw [nextBalanced,step]
        rw [Function.iterate_fixed e,decision,step]
      | proper a =>
        have e : nextBalanced visit r = r := by rw [nextBalanced,step]
        rw [Function.iterate_fixed e,decision,step]
      | smaller a lt =>
        have e : nextBalanced visit r = a := by rw [nextBalanced,step]
        have cut := (dim_drop lt).trans_le hk
        cases k with
        | zero => exact (Nat.not_lt_zero _ cut).elim
        | succ k =>
          rw [Function.iterate_succ_apply,e]
          exact ih k (Nat.lt_succ_self _) a (Nat.le_of_succ_le_succ cut)

theorem last (r : Ready f g T) :
    decision visit ((nextBalanced visit)^[t] r) = some (drive visit r).output :=
  stopped visit t r _

end GI.Auxiliary.Common.Regular.Record
