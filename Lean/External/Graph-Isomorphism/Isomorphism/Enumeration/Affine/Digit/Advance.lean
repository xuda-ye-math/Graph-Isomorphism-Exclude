module

public import Isomorphism.Quartic.Affine.Digit.Advance
public import GIMachine.Enumeration.Affine.Descent.Problem
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.Enumeration.Affine.Digit.Cursor
public import Isomorphism.Enumeration.Affine.Induced.Interface
public import Isomorphism.Enumeration.Affine.Induced.Pull
public import Isomorphism.Enumeration.Affine.Seed.Flow
public import Isomorphism.Enumeration.Affine.Short.Interface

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

theorem enumerationPrepare (solve : Solvable.Solver) (k : ℕ) :
    Flow k (fun a => (e a).d) (fun a => (e a).enumerationCap) (fun a => (e a).live (q a))
      (fun a => Driver.frame ((e a).live (q a)) ++ (e a).question.input) := by
  apply Seed.enumerationScaled (d := fun a => (e a).d) (N := fun a => (e a).N) i _ _
    (fun a => (e a).hd) (fun a => (e a).h.large)
  intro Δ hw hd _
  have t := Live.read (z := fun a => (e a).toCase) (q := q) hw
  have m := Marked.of_visible (z := e) t.basic hd
  exact (Fields.frame_word hw).append (m.question solve)

theorem advance_run_enumeration (solve : Solvable.Solver) (pull : Induced.EnumerationPulls i (1+i) E) (k : ℕ) :
    Flow k (fun a => (e a).d) (fun a => (e a).enumerationCap) (fun a => (e a).live (q a))
      (fun a => (e a).advance E (q a)) := by
  have call := (pull (fun a => (e a).question) (k+1)).framed (fun a => (e a).live (q a))
  have result := finish (E := E) e q (Restrict.input _)
  exact (enumerationPrepare e q solve k).seq (call.seq (Flow.word result))

end Witness

theorem enumerationAdvances (solve : Solvable.Solver) (short : Descent.EnumerationIntersections i (1+i) E) :
    EnumerationAdvances i E := by
  intro β z q k
  let b := fun a => (z a).moving
  have h := Live.read (z := z) (q := q) (Restrict.input _)
  refine (Flow.word h.classify).seq (Flow.branch b ?_ ?_)
  · let e : {a // b a = true} → Witness i := fun a =>
      ⟨z a.val,((z a.val).moved a.property).choose,((z a.val).moved a.property).choose_spec⟩
    exact Witness.advance_run_enumeration e (fun a => q a.val) solve (Induced.enumerationPulls short) k
  · let f : {a // b a = false} → Case i := fun a => z a.val
    have t := Live.read (z := f) (q := fun a => q a.val) (Restrict.input _)
    exact Flow.word (t.terminate.congr fun a => ((f a).fixed_advance E (q a.val) a.property).symm)

end GI.RAM.First.Quartic.Inflation.Affine.Digit
