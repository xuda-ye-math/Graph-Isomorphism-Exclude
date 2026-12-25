module

public import GIMachine.First.Quartic.LabelStack.Batch

@[expose] public section

/-!
# Exact requests and charge for a recursive batch

Two local transitions are used per child in addition to the child's
own charge. A bound on the total lengths of the initial queue and
the final replies also bounds every partial accumulator.
-/

namespace GI.RAM.First.Quartic.LabelStack

open Labels

variable {Q I : Type} {E F : Step Q} {u : ℕ}

def footprint (s h a r t : Bits) :=
  4 * (s.length + h.length + a.length + r.length + t.length) + 10

def charges (m : I → ℕ) (jobs : List I) := (jobs.map fun i => 2 + m i).sum

theorem charges_eq (m : I → ℕ) (jobs : List I) :
    charges m jobs = 2 * jobs.length + (jobs.map m).sum := by
  induction jobs with
  | nil => simp [charges]
  | cons i jobs ih =>
    rw [charges] at ih ⊢
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem scan (s h a : Bits) (x y : I → Bits) (l : I → List Q) (m : I → ℕ) (jobs : List I)
    {z : Bits} {q : List Q} {n : ℕ}
    (hw : footprint s h a (frames x jobs) (frames y jobs) ≤ u)
    (each : ∀ i ∈ jobs, Trace (scanner E F) u (start (h ++ x i)) (y i) (l i) (m i))
    (finish : Trace (scanner E F) u (queue s h (a ++ frames y jobs) []) z q n) :
    Trace (scanner E F) u (queue s h a (frames x jobs)) z
      (jobs.flatMap l ++ q) (charges m jobs + n) := by
  induction jobs generalizing a with
  | nil =>
    simpa only [frames,List.flatMap_nil,List.append_nil,List.nil_append,charges,
      List.map_nil,List.sum_nil,Nat.zero_add] using finish
  | cons i jobs ih =>
    rw [frames_cons,frames_cons] at hw
    unfold footprint at hw
    rw [pair_length,pair_length] at hw
    have ih' := ih (a ++ Driver.frame (y i))
      (by unfold footprint; rw [List.length_append,Driver.frame_length]; omega)
      (fun j hj => each j (List.mem_cons_of_mem i hj)) (by
        rw [List.append_assoc]
        rw [frames,List.flatMap_cons] at finish
        exact finish)
    have hr := Trace.tail (E := scanner E F)
      (by rw [pair_length,cache_length]; omega)
      (dispatch_reply E F s h a (frames x jobs) (y i)) ih'
    have hs := Trace.call (E := scanner E F)
      (by rw [queue_length,pair_length]; omega)
      (by rw [save_length]; omega)
      (dispatch_job E F s h a (x i) (frames x jobs))
      (each i List.mem_cons_self) hr
    rw [frames_cons,List.flatMap_cons,List.append_assoc]
    simp only [List.nil_append] at hs
    refine Trace.raise hs ?_
    rw [charges,charges,List.map_cons,List.sum_cons]
    omega

theorem queue_last {s h a r : Bits} (size : footprint s h [] r a ≤ u) :
    (queue s h a []).length ≤ u := by
  unfold footprint at size
  rw [queue_length,List.length_nil]
  omega

end GI.RAM.First.Quartic.LabelStack
