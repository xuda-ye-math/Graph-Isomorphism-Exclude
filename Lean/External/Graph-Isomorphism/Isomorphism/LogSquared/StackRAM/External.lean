module

public import Isomorphism.LogSquared.StackRAM.Return

@[expose] public section

/-!
# An external question either stops now or consumes one frame
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.Stack

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.Driver (frame)

variable {R : Rule} {M n : ℕ} {x y h w s v : Bits} {b : Bool} {l : List Call}

variable {e : Call}

theorem next_call {h₀ : List Call} (e : Call) (ok : R x (script (h₀ ++ e :: l)) y) :
    R x (script ((h₀ ++ [e]) ++ l)) y := by
  rwa [List.append_assoc,List.singleton_append]

theorem weight_cons : weight (e :: l) = e.cost + weight l := by
  simp [weight]

theorem external (ih : Running R M x y l) (he : e.child = false)
    (log : e.log = [(e.arg,e.reply)]) : Running R M x y (e :: l) := by
  intro pre ok w b v seen s hs
  rw [List.flatMap_cons,log,List.singleton_append] at seen
  have ask := issue (w := w) (s := s) ok
  rw [he] at ask
  cases seen with
  | ask =>
    refine ⟨1,.step ask ?_ (.nil _),?_⟩
    · intro h
      contradiction
    simp [remains]
  | @read _ t _ _ _ _ rest =>
    obtain ⟨k,run,paid⟩ := ih (pre ++ [e]) (next_call e ok) rest s hs
    rw [extend_tape] at run
    rw [receive] at ask
    refine ⟨k+1,.step ask (fun _ => grow_external _) run,?_⟩
    rw [weight_cons,List.length_append,Driver.frame_length]
    omega

end GI.LogSquared.Feedback.Stack
end
