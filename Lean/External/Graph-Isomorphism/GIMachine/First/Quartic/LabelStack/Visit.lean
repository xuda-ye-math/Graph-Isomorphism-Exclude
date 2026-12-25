module

public import GIMachine.First.Quartic.LabelStack.Width
public import GIMachine.First.Quartic.LabelStack.Price

@[expose] public section

/-!
# Composite certificates for one recursive visit

The low side of a grouping is followed by a single tail call.
A refinement logs its cell table first, then all its descendants,
and finally performs the local merge.
-/

namespace GI.RAM.First.Quartic.LabelStack

open GI.Tables.Label Labels

variable {I Q : Type} {E F : Step Q} {n V a b t : ℕ}
    {s h x y z : Bits} {u v : I → Bits} {l : I → List Q} {jobs : List I}
    {w : I → ℕ} {p r : List Q}

theorem grouping {U : ℕ} (hn : 2 ≤ n) (hv : 1 ≤ V)
    (hx : (start x).length ≤ width n) (hl : jobs.length ≤ n^2)
    (hs : (jobs.map w).sum ≤ V) (hu : U ≤ V)
    (size : footprint s h [] (frames u jobs) (frames v jobs) ≤ width n)
    (beginStep : E x (.tail (queue s h [] (frames u jobs))) [])
    (finishStep : F (pair s (frames v jobs)) (.tail y) [])
    (low : ∀ i ∈ jobs, Trace (scanner E F) (width n) (start (h ++ u i)) (v i)
      (l i) (price n a (w i)))
    (high : Trace (scanner E F) (width n) y z r (price n b U)) :
    Trace (scanner E F) (width n) (start x) z (jobs.flatMap l ++ r)
      (price n (1+(a+b)) V) := by
  have last := Trace.tail (queue_last size)
    (dispatch_finish E F s h _ finishStep) high
  have batch := scan s h [] u v l (fun i => price n a (w i)) jobs size low last
  exact (Trace.tail hx (initial E F beginStep) batch).raise (group_cost hn hv jobs w hl hs hu)

theorem refining (hn : 2 ≤ n) (hv : 1 ≤ V)
    (hx : (start x).length ≤ width n) (hl : jobs.length ≤ n^2)
    (hs : (jobs.map w).sum ≤ t^2 * V)
    (size : footprint s h [] (frames u jobs) (frames v jobs) ≤ width n)
    (beginStep : E x (.tail (queue s h [] (frames u jobs))) p)
    (finishStep : F (pair s (frames v jobs)) (.done z) [])
    (child : ∀ i ∈ jobs, Trace (scanner E F) (width n) (start (h ++ u i)) (v i)
      (l i) (price n a (w i))) :
    Trace (scanner E F) (width n) (start x) z (p ++ jobs.flatMap l)
      (price n (1+t^2*a) V) := by
  have last := Trace.done (queue_last size) (dispatch_finish E F s h _ finishStep)
  have batch := scan s h [] u v l (fun i => price n a (w i)) jobs size child last
  rw [List.append_nil] at batch
  exact (Trace.tail hx (initial E F beginStep) batch).raise (refine_cost hn hv jobs w hl hs)

end GI.RAM.First.Quartic.LabelStack
