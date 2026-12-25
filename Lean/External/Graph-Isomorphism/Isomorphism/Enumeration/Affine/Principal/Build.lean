module

public import Isomorphism.Quartic.Affine.Principal.Build
public import GIMachine.Enumeration.Affine.Descent.Bounds
public import GIMachine.Enumeration.Affine.Descent.Problem
public import GIMachine.Enumeration.Affine.Principal.Width
public import GIReduce.Bound.Enumeration.Inflation.Scale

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

def EnumerationTraverses (i : ℕ) :=
  Routine (fun z : Leaf i => z.d) (fun z => z.enumerationCap)
    (fun z => z.input) (Collect.result H)

def EnumerationBuilds (i : ℕ) :=
  Routine (fun z : Leaf i => z.d) (fun z => z.enumerationCap)
    (fun z => z.input) (output H)

theorem state_bound_enumeration (z : Leaf i) (j : ℕ) :
    (state H z j).length ≤ z.enumerationCap ^ statePower := by
  rw [state,input,List.length_append]
  exact GI.Tables.Size.plus z.enumerationTwo
    (frame_bound z.enumerationTwo (Collect.restriction_bound_enumeration z (path H z j))) z.input_bound_enumeration

variable {α : Type} {k : ℕ} (z : α → Leaf i) (sub : EnumerationTraverses H i)

include sub in
theorem enumerationQuery (r : ∀ j, (z j).M.Restriction) :
    Flow k (fun j => (z j).d) (fun j => (z j).enumerationCap)
      (fun j => input (z j) (r j)) (fun j =>
        Driver.frame (input (z j) (r j)) ++ response H (z j) (r j)) := by
  let saved := fun j => input (z j) (r j)
  have hx := Restrict.input saved
  have hq := (sub (fun j => child (z j) (r j)) (k+1)).framed saved
  exact (Flow.word ((Fields.frame_word hx).append (prepare z r hx))).seq hq

include sub in
theorem enumerationCycle (j : α → ℕ) :
    Flow k (fun t => (z t).d) (fun t => (z t).enumerationCap)
      (fun t => state H (z t) (j t)) (fun t => state H (z t) (j t+1)) := by
  let r := fun t => path H (z t) (j t)
  refine (enumerationQuery H z sub r).seq (Flow.word ?_)
  have hw := Restrict.input (fun t =>
    Driver.frame (input (z t) (r t)) ++ response H (z t) (r t))
  obtain ⟨hr,ho⟩ := Fields.split hw
  apply (advance H z r hr ho).congr
  intro t
  exact congrArg (input (z t)) (next_eq H (z t) (j t))

include sub in
theorem enumerationFinish :
    Flow k (fun t => (z t).d) (fun t => (z t).enumerationCap)
      (fun t => state H (z t) (z t).M.dimension) (fun t => output H (z t)) := by
  let r := fun t => path H (z t) (z t).M.dimension
  refine (enumerationQuery H z sub r).seq (Flow.word ?_)
  have hw := Restrict.input (fun t =>
    Driver.frame (input (z t) (r t)) ++ response H (z t) (r t))
  obtain ⟨hr,ho⟩ := Fields.split hw
  exact end_word H z hr ho

include sub in
theorem enumerationBuild : EnumerationBuilds H i := by
  intro β f k
  let w := fun t j => state H (f t) j
  have hn := length H f (Restrict.input _)
  have body := enumerationCycle (k := k+1) H (fun t : β × ℕ => f t.1) sub Prod.snd
  have loop := Flow.iterateCap (w := w) (d := fun t => (f t).d) (C := fun t => (f t).enumerationCap)
    statePower hn (fun t j _ => state_bound_enumeration H (f t) j) body
  exact ((Flow.word (begin_word H f (Restrict.input _))).seq loop).seq (enumerationFinish H f sub)

end Chain
end GI.RAM.First.Quartic.Inflation.Affine.Principal
