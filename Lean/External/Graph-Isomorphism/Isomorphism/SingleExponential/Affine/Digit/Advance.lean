module

public import Isomorphism.Quartic.Affine.Digit.Advance
public import GIMachine.SingleExponential.Affine.Descent.Problem
public import GIReduce.Bound.SingleExponential.Inflation.Scale
public import Isomorphism.SingleExponential.Affine.Digit.Cursor
public import Isomorphism.SingleExponential.Affine.Induced.Interface
public import Isomorphism.SingleExponential.Affine.Induced.Pull
public import Isomorphism.SingleExponential.Affine.Seed.Flow
public import Isomorphism.SingleExponential.Affine.Short.Interface

@[expose] public section

/-!
# Execution of one digit inspection
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic.Aligned.Common
open GI.RAM.QuarticProjection.Inflation.Linear

variable {i : ℕ} {α : Type} {Γ : Context α} {E : Short.Engine}

namespace Witness

variable (z : Witness i)

variable (e : α → Witness i) (q : ∀ a, (e a).M.G)

theorem singleExponentialPrepare (solve : Solvable.Solver) (k : ℕ) :
    Flow k (fun a => (e a).d) (fun a => (e a).singleExponentialCap) (fun a => (e a).live (q a))
      (fun a => Driver.frame ((e a).live (q a)) ++ (e a).question.input) := by
  apply Seed.singleExponentialScaled (d := fun a => (e a).d) (N := fun a => (e a).N) i _ _
    (fun a => (e a).hd) (fun a => (e a).h.large)
  intro Δ hw hd _
  have t := Live.read (z := fun a => (e a).toCase) (q := q) hw
  have m := Marked.of_visible (z := e) t.basic hd
  exact (Fields.frame_word hw).append (m.question solve)

theorem advance_run_singleExponential (solve : Solvable.Solver) (pull : Induced.SingleExponentialPulls i (1+i) E) (k : ℕ) :
    Flow k (fun a => (e a).d) (fun a => (e a).singleExponentialCap) (fun a => (e a).live (q a))
      (fun a => (e a).advance E (q a)) := by
  have call := (pull (fun a => (e a).question) (k+1)).framed (fun a => (e a).live (q a))
  have result := finish (E := E) e q (Restrict.input _)
  exact (singleExponentialPrepare e q solve k).seq (call.seq (Flow.word result))

end Witness

theorem singleExponentialAdvances (solve : Solvable.Solver) (short : Descent.SingleExponentialIntersections i (1+i) E) :
    SingleExponentialAdvances i E := by
  intro β z q k
  let b := fun a => (z a).moving
  have h := Live.read (z := z) (q := q) (Restrict.input _)
  refine (Flow.word h.classify).seq (Flow.branch b ?_ ?_)
  · let e : {a // b a = true} → Witness i := fun a =>
      ⟨z a.val,((z a.val).moved a.property).choose,((z a.val).moved a.property).choose_spec⟩
    exact Witness.advance_run_singleExponential e (fun a => q a.val) solve (Induced.singleExponentialPulls short) k
  · let f : {a // b a = false} → Case i := fun a => z a.val
    have t := Live.read (z := f) (q := fun a => q a.val) (Restrict.input _)
    exact Flow.word (t.terminate.congr fun a => ((f a).fixed_advance E (q a.val) a.property).symm)

end GI.RAM.First.Quartic.Inflation.Affine.Digit
