module

public import Isomorphism.Quartic.Affine.Principal.Traverse
public import GIMachine.Enumeration.Affine.Descent.Problem
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.Enumeration.Affine.Advance.Interface
public import Isomorphism.Enumeration.Affine.Principal.Dispatch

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

theorem tape_step_enumeration (z : Leaf i) (j : ℕ) :
    Control.either (enumerationForward H i) (enumerationBackward i a) z.d z.enumerationCap
      (tape z H j) (tape z H (j+1)) := by
  unfold tape
  rw [Function.iterate_succ_apply']
  exact dispatch_step_enumeration H z _

variable {α : Type} {Γ : Context α} (z : α → Leaf i)

theorem enumerationTraverse (adv : EnumerationAdvances i H) (join : Assembles)
    (e : ℕ) (small : ∀ (t : Leaf i) j, j ≤ 2*t.M.dimension^2 →
      (tape t H j).length ≤ t.enumerationCap^e) :
    Routine (fun t : Leaf i => t.d) (fun t => t.enumerationCap)
      (fun t => t.input) (result H) := by
  intro β f k
  let w := fun j l => tape (f j) H l
  have h₀ := start H f (Restrict.input _)
  have hn := rounds H f (Restrict.input _)
  have machine : Runs (Control.either (enumerationForward H i) (enumerationBackward i a)) :=
    Runs.branch (forward_runs_enumeration H adv join) (backward_runs_enumeration join)
  have body := machine (fun z : β × ℕ => (f z.1).d) (fun z => (f z.1).enumerationCap)
    (fun z => w z.1 z.2) (fun z => w z.1 (z.2+1))
    (fun z => tape_step_enumeration H (f z.1) z.2) (k+1)
  have loop := Flow.iterateCap (w := w) (d := fun j => (f j).d) (C := fun j => (f j).enumerationCap)
    e hn (fun j => small (f j)) body
  exact ((Flow.word h₀).seq loop).seq (Flow.word (read_result H f (Restrict.input _)))

end Collect
end GI.RAM.First.Quartic.Inflation.Affine.Principal
