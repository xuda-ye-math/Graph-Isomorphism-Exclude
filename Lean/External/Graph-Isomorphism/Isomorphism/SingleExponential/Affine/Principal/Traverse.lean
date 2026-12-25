module

public import Isomorphism.Quartic.Affine.Principal.Traverse
public import GIMachine.SingleExponential.Affine.Descent.Problem
public import GIReduce.Bound.SingleExponential.Inflation.Scale
public import Isomorphism.SingleExponential.Affine.Advance.Interface
public import Isomorphism.SingleExponential.Affine.Principal.Dispatch

@[expose] public section

/-!
# Compiling one complete centralizer traversal
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open Descent GI.RAM.Quartic.Aligned.Common GI.RAM.QuarticProjection.Inflation.Linear

namespace Collect

open GI.Vector.Affine.Frame Control

variable {a i : ℕ} (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a)

theorem tape_step_singleExponential (z : Leaf i) (j : ℕ) :
    Control.either (singleExponentialForward H i) (singleExponentialBackward i a) z.d z.singleExponentialCap
      (tape z H j) (tape z H (j+1)) := by
  unfold tape
  rw [Function.iterate_succ_apply']
  exact dispatch_step_singleExponential H z _

variable {α : Type} {Γ : Context α} (z : α → Leaf i)

theorem singleExponentialTraverse (adv : SingleExponentialAdvances i H) (join : Assembles)
    (e : ℕ) (small : ∀ (t : Leaf i) j, j ≤ 2*t.M.dimension^2 →
      (tape t H j).length ≤ t.singleExponentialCap^e) :
    Routine (fun t : Leaf i => t.d) (fun t => t.singleExponentialCap)
      (fun t => t.input) (result H) := by
  intro β f k
  let w := fun j l => tape (f j) H l
  have h₀ := start H f (Restrict.input _)
  have hn := rounds H f (Restrict.input _)
  have machine : Runs (Control.either (singleExponentialForward H i) (singleExponentialBackward i a)) :=
    Runs.branch (forward_runs_singleExponential H adv join) (backward_runs_singleExponential join)
  have body := machine (fun z : β × ℕ => (f z.1).d) (fun z => (f z.1).singleExponentialCap)
    (fun z => w z.1 z.2) (fun z => w z.1 (z.2+1))
    (fun z => tape_step_singleExponential H (f z.1) z.2) (k+1)
  have loop := Flow.iterateCap (w := w) (d := fun j => (f j).d) (C := fun j => (f j).singleExponentialCap)
    e hn (fun j => small (f j)) body
  exact ((Flow.word h₀).seq loop).seq (Flow.word (read_result H f (Restrict.input _)))

end Collect
end GI.RAM.First.Quartic.Inflation.Affine.Principal
