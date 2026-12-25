module

public import Isomorphism.Quartic.Affine.Principal.Traverse
public import GIMachine.Quartic.Affine.Principal.Path

@[expose] public section

/-!
# Compiling the outer restriction chain

The protected input of a child traversal consists of the original
packet and the current restriction record. Each child uses the same
degree and capacity, so composing the projection after the traversal
never increases the next allowance.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open Descent GI.RAM.Quartic.Aligned.Common GI.RAM.QuarticProjection.Inflation.Linear


namespace Chain

variable {a i : ℕ} (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a)

def Traverses (i : ℕ) :=
  Routine (fun z : Leaf i => z.d) (fun z => z.cap)
    (fun z => z.input) (Collect.result H)

def Builds (i : ℕ) :=
  Routine (fun z : Leaf i => z.d) (fun z => z.cap)
    (fun z => z.input) (output H)

def statePower := max (15*17+2) 193 + 1

theorem state_bound (z : Leaf i) (j : ℕ) :
    (state H z j).length ≤ z.cap ^ statePower := by
  rw [state,input,List.length_append]
  exact GI.Tables.Size.plus z.two
    (frame_bound z.two (Collect.restriction_bound z (path H z j))) z.input_bound

variable {α : Type} {k : ℕ} (z : α → Leaf i) (sub : Traverses H i)

include sub in
theorem query (r : ∀ j, (z j).M.Restriction) :
    Flow k (fun j => (z j).d) (fun j => (z j).cap)
      (fun j => input (z j) (r j)) (fun j =>
        Driver.frame (input (z j) (r j)) ++ response H (z j) (r j)) := by
  let saved := fun j => input (z j) (r j)
  have hx := Restrict.input saved
  have hq := (sub (fun j => child (z j) (r j)) (k+1)).framed saved
  exact (Flow.word ((Fields.frame_word hx).append (prepare z r hx))).seq hq

include sub in
theorem cycle (j : α → ℕ) :
    Flow k (fun t => (z t).d) (fun t => (z t).cap)
      (fun t => state H (z t) (j t)) (fun t => state H (z t) (j t+1)) := by
  let r := fun t => path H (z t) (j t)
  refine (query H z sub r).seq (Flow.word ?_)
  have hw := Restrict.input (fun t =>
    Driver.frame (input (z t) (r t)) ++ response H (z t) (r t))
  obtain ⟨hr,ho⟩ := Fields.split hw
  apply (advance H z r hr ho).congr
  intro t
  exact congrArg (input (z t)) (next_eq H (z t) (j t))

theorem length {Γ : Context α} (h : Word Γ (fun t => state H (z t) 0)) :
    Num Γ (fun t => (z t).M.dimension) := by
  unfold state input at h
  exact (Problem.read (fun j => (z j).toProblem) (Fields.split h).2).2.dimension

include sub in
theorem finish :
    Flow k (fun t => (z t).d) (fun t => (z t).cap)
      (fun t => state H (z t) (z t).M.dimension) (fun t => output H (z t)) := by
  let r := fun t => path H (z t) (z t).M.dimension
  refine (query H z sub r).seq (Flow.word ?_)
  have hw := Restrict.input (fun t =>
    Driver.frame (input (z t) (r t)) ++ response H (z t) (r t))
  obtain ⟨hr,ho⟩ := Fields.split hw
  exact end_word H z hr ho

include sub in
theorem build : Builds H i := by
  intro β f k
  let w := fun t j => state H (f t) j
  have hn := length H f (Restrict.input _)
  have body := cycle (k := k+1) H (fun t : β × ℕ => f t.1) sub Prod.snd
  have loop := Flow.iterateCap (w := w) (d := fun t => (f t).d) (C := fun t => (f t).cap)
    statePower hn (fun t j _ => state_bound H (f t) j) body
  exact ((Flow.word (begin_word H f (Restrict.input _))).seq loop).seq (finish H f sub)

end Chain
end GI.RAM.First.Quartic.Inflation.Affine.Principal
