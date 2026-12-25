module

public import GIMachine.First.Quartic.LabelStack.Trace
public import GIMachine.First.Quartic.LabelStack.Queue

@[expose] public section

/-!
# A batch as a sequence of stack operations

Recursive low-side jobs and alternative jobs have a common envelope.
The interpreter stores that prefix only once, then applies it to the
next subproblem. Responses are framed and appended in forward order.
Once the pending queue is empty, the continuation receives precisely
its original context and the complete ordered reply stream.
-/

namespace GI.RAM.First.Quartic.LabelStack

open Labels

variable {Q : Type}

def branch (yes no : Step Q) : Step Q
  | [], _, _ => False
  | true :: w, a, l => yes w a l
  | false :: w, a, l => no w a l

def cache (s h a r : Bits) := pair s (pair h (pair a r))

def start (x : Bits) := false :: false :: x

def queue (s h a r : Bits) := false :: true :: decide (0 < r.length) :: cache s h a r

def waiting : Step Q := fun x j l =>
  ∃ s h a y r, x = cache s h a (pair y r) ∧ j = .call (cache s h a r) (start (h ++ y)) ∧ l = []

def returning : Step Q := fun x j l =>
  ∃ s h a r z, x = (pair (cache s h a r) z).tail ∧
    j = .tail (queue s h (a ++ Driver.frame z) r) ∧ l = []

def completed (F : Step Q) : Step Q := fun x j l =>
  ∃ s h a, x = cache s h a [] ∧ F (pair s a) j l

def scanner (E F : Step Q) : Step Q :=
  branch returning (branch (branch waiting (completed F)) E)

variable (E F : Step Q)

theorem initial {x : Bits} {j : Jump} {l : List Q} (he : E x j l) :
    scanner E F (start x) j l := he

theorem cache_length (s h a r : Bits) :
    (cache s h a r).length = 2*s.length + 2*h.length + 2*a.length + r.length + 3 := by
  simp only [cache,pair_length]
  omega

theorem queue_length (s h a r : Bits) :
    (queue s h a r).length = 2*s.length + 2*h.length + 2*a.length + r.length + 6 := by
  simp only [queue,List.length_cons,cache_length]

theorem save_length (s h a r : Bits) :
    (save (cache s h a r)).length =
      4*s.length + 4*h.length + 4*a.length + 2*r.length + 10 := by
  simp only [save, Affine.Control.lower, Affine.Control.tag,List.length_cons,Driver.frame_length,
    cache_length]
  omega

theorem stash_bit (s h a r z : Bits) :
    true :: (pair (cache s h a r) z).tail = pair (cache s h a r) z := by
  rw [pair,frame,cache_length]
  rfl

theorem dispatch_job (s h a y r : Bits) :
    scanner E F (queue s h a (pair y r)) (.call (cache s h a r) (start (h ++ y))) [] := by
  have hp : 0 < (pair y r).length := by rw [pair_length]; omega
  rw [queue,decide_eq_true hp]
  exact ⟨s,h,a,y,r,rfl,rfl,rfl⟩

theorem dispatch_reply (s h a r z : Bits) :
    scanner E F (pair (cache s h a r) z) (.tail (queue s h (a ++ Driver.frame z) r)) [] := by
  rw [← stash_bit]
  exact ⟨s,h,a,r,z,rfl,rfl,rfl⟩

theorem dispatch_finish (s h a : Bits) {j : Jump} {l : List Q} (hf : F (pair s a) j l) :
    scanner E F (queue s h a []) j l :=
  ⟨s,h,a,rfl,hf⟩

end GI.RAM.First.Quartic.LabelStack
