module

public import Isomorphism.Quartic.Affine.Digit.Execution
public import GIMachine.SingleExponential.Affine.Descent.Problem
public import GIReduce.Bound.SingleExponential.Inflation.Scale
public import Isomorphism.SingleExponential.Affine.Digit.Budget
public import Isomorphism.SingleExponential.Affine.Digit.Cursor
public import Isomorphism.SingleExponential.Affine.Digit.Interface

@[expose] public section

/-!
# Executing the bounded digit loop
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit.Cursor

open Formula Image GI.Faithful GI.Vector.Affine
open Principal.Control GI.RAM.QuarticProjection.Inflation.Linear

variable {i : ℕ} {E : Short.Engine}

def singleExponentialActiveRow (i : ℕ) (E : Short.Engine) : Relation :=
  Principal.Control.row (fun t : Σ z : Case i, z.M.G => t.1.d) (fun t => t.1.singleExponentialCap)
    (fun t => t.1.live t.2) (fun t => t.1.advance E t.2)

theorem active_program_singleExponential (h : SingleExponentialAdvances i E) : Principal.Control.Runs (singleExponentialActiveRow i E) :=
  from_routine fun e => h (fun a => (e a).1) (fun a => (e a).2)

theorem singleExponentialTransition {z : Case i} (c : Cursor z) :
    either (singleExponentialActiveRow i E) rest z.d z.singleExponentialCap c.wire (wire (step E c)) := by
  cases c with
  | active t sh q =>
    exact ⟨⟨z.replace t sh,q⟩,rfl,rfl,rfl,active_step E t sh q⟩
  | found => rfl
  | failed => rfl

variable {α : Type} {Γ : Context α} (z : α → Case i)

theorem singleExponentialExecute (h : SingleExponentialAdvances i E) : Digit.SingleExponentialRuns i E := by
  intro β f k
  let w := fun a j => wire (tape E (f a) j)
  have h0 := start (E := E) f (Restrict.input _)
  have hn := counter (E := E) f (Restrict.input _)
  have machine : Principal.Control.Runs (either (singleExponentialActiveRow i E) rest) :=
    Principal.Control.Runs.branch (active_program_singleExponential h) rest_program
  have body := machine (fun t : β × ℕ => (f t.1).d) (fun t => (f t.1).singleExponentialCap)
    (fun t => w t.1 t.2) (fun t => w t.1 (t.2+1)) (fun t => by
      dsimp only [w]
      rw [tape_step]
      exact singleExponentialTransition _) (k+1)
  have loop := Flow.iterateCap (w := w) (d := fun a => (f a).d) (C := fun a => (f a).singleExponentialCap)
    260 hn (fun _ _ _ => wire_bound_singleExponential _) body
  exact ((Flow.word h0).seq loop).seq (Flow.word (read_final (E := E) f (Restrict.input _)))

end GI.RAM.First.Quartic.Inflation.Affine.Digit.Cursor
