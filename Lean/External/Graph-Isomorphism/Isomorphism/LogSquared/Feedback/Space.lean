module

public import Isomorphism.LogSquared.Feedback.Suspend

@[expose] public section

/-!
# One common bound for every replay of a fixed dialogue

Count framed replies in occurrence order. The tape bounds both the
number of iterations and the length of any individual reply.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.CoreRAM

namespace Deck

variable (x : Deck) {pre rem : Script}

def space := 2*x.input.length + 2 + (tape x.log).length

theorem count : x.log.length ≤ (tape x.log).length := by
  generalize x.log = l
  induction l with
  | nil => exact le_rfl
  | cons z l ih =>
    change _ ≤ (Driver.frame z.2 ++ tape l).length
    rw [List.length_append,Driver.frame_length,List.length_cons]
    omega

theorem storage (h : pre ++ rem = x.log) : (x.saved pre).length+1 ≤ x.space := by
  rw [saved,pair_length,space,← h]
  simp only [tape,List.flatMap_append,List.length_append]
  omega

theorem resume_size {q r : Bits} (h : pre ++ (q,r) :: rem = x.log) :
    (resumed (x.saved pre) r).length+1 ≤ 3*x.space+3 := by
  have hi := x.storage h
  have hr : r.length ≤ x.space := by
    rw [space,← h,tape,List.flatMap_append,List.flatMap_cons,List.length_append,
      List.length_append,Driver.frame_length]
    dsimp only
    omega
  rw [resumed,List.length_cons,List.length_append,Driver.frame_length]
  omega

def children (child : Program) (k n : ℕ) :=
  ∀ z ∈ x.log, Charge child (k+1) (header x.d z.1) z.2 n

end Deck

end GI.LogSquared.Feedback
end
