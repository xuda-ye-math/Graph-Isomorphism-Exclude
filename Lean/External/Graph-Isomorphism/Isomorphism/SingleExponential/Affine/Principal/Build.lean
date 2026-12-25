module

public import Isomorphism.Quartic.Affine.Principal.Build
public import GIMachine.SingleExponential.Affine.Descent.Bounds
public import GIMachine.SingleExponential.Affine.Descent.Problem
public import GIMachine.SingleExponential.Affine.Principal.Width
public import GIReduce.Bound.SingleExponential.Inflation.Scale

@[expose] public section

/-!
# Compiling the outer restriction chain
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open Descent GI.RAM.Quartic.Aligned.Common GI.RAM.QuarticProjection.Inflation.Linear

namespace Chain

variable {a i : ℕ} (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a)

def SingleExponentialTraverses (i : ℕ) :=
  Routine (fun z : Leaf i => z.d) (fun z => z.singleExponentialCap)
    (fun z => z.input) (Collect.result H)

def SingleExponentialBuilds (i : ℕ) :=
  Routine (fun z : Leaf i => z.d) (fun z => z.singleExponentialCap)
    (fun z => z.input) (output H)

theorem state_bound_singleExponential (z : Leaf i) (j : ℕ) :
    (state H z j).length ≤ z.singleExponentialCap ^ statePower := by
  rw [state,input,List.length_append]
  exact GI.Tables.Size.plus z.singleExponentialTwo
    (frame_bound z.singleExponentialTwo (Collect.restriction_bound_singleExponential z (path H z j))) z.input_bound_singleExponential

variable {α : Type} {k : ℕ} (z : α → Leaf i) (sub : SingleExponentialTraverses H i)

include sub in
theorem singleExponentialQuery (r : ∀ j, (z j).M.Restriction) :
    Flow k (fun j => (z j).d) (fun j => (z j).singleExponentialCap)
      (fun j => input (z j) (r j)) (fun j =>
        Driver.frame (input (z j) (r j)) ++ response H (z j) (r j)) := by
  let saved := fun j => input (z j) (r j)
  have hx := Restrict.input saved
  have hq := (sub (fun j => child (z j) (r j)) (k+1)).framed saved
  exact (Flow.word ((Fields.frame_word hx).append (prepare z r hx))).seq hq

include sub in
theorem singleExponentialCycle (j : α → ℕ) :
    Flow k (fun t => (z t).d) (fun t => (z t).singleExponentialCap)
      (fun t => state H (z t) (j t)) (fun t => state H (z t) (j t+1)) := by
  let r := fun t => path H (z t) (j t)
  refine (singleExponentialQuery H z sub r).seq (Flow.word ?_)
  have hw := Restrict.input (fun t =>
    Driver.frame (input (z t) (r t)) ++ response H (z t) (r t))
  obtain ⟨hr,ho⟩ := Fields.split hw
  apply (advance H z r hr ho).congr
  intro t
  exact congrArg (input (z t)) (next_eq H (z t) (j t))

include sub in
theorem singleExponentialFinish :
    Flow k (fun t => (z t).d) (fun t => (z t).singleExponentialCap)
      (fun t => state H (z t) (z t).M.dimension) (fun t => output H (z t)) := by
  let r := fun t => path H (z t) (z t).M.dimension
  refine (singleExponentialQuery H z sub r).seq (Flow.word ?_)
  have hw := Restrict.input (fun t =>
    Driver.frame (input (z t) (r t)) ++ response H (z t) (r t))
  obtain ⟨hr,ho⟩ := Fields.split hw
  exact end_word H z hr ho

include sub in
theorem singleExponentialBuild : SingleExponentialBuilds H i := by
  intro β f k
  let w := fun t j => state H (f t) j
  have hn := length H f (Restrict.input _)
  have body := singleExponentialCycle (k := k+1) H (fun t : β × ℕ => f t.1) sub Prod.snd
  have loop := Flow.iterateCap (w := w) (d := fun t => (f t).d) (C := fun t => (f t).singleExponentialCap)
    statePower hn (fun t j _ => state_bound_singleExponential H (f t) j) body
  exact ((Flow.word (begin_word H f (Restrict.input _))).seq loop).seq (singleExponentialFinish H f sub)

end Chain
end GI.RAM.First.Quartic.Inflation.Affine.Principal
