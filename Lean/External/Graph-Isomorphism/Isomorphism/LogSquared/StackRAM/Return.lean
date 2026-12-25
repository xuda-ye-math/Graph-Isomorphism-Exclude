module

public import Isomorphism.LogSquared.StackRAM.Account

@[expose] public section

/-!
# The last local step and the space used by a descent
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.Stack

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.Driver (frame)

variable {R : Rule} {M n : ℕ} {x y h w s v : Bits} {b : Bool} {l : List Call}

theorem pop_space (hy : y.length ≤ M) (x h w s : Bits)
    (active : (finish y w s).headD false = false) (saved : Saved s) :
    (finish y w s).length ≤ (live x h w s).length + space M := by
  rcases saved with rfl | ⟨a,t,r,rfl⟩
  · contradiction
  rw [pop,live_length,live_length]
  simp only [save,List.length_append,Driver.frame_length,space]
  omega

theorem push_space (q : Bits) (hq : q.length ≤ M) (x h w s : Bits) :
    (live q [] w (save x h s)).length ≤ (live x h w s).length + space M := by
  rw [live_length,live_length]
  simp only [save,List.length_append,List.length_nil,Driver.frame_length,space]
  omega

theorem finished (hy : y.length ≤ M) : Running R M x y [] := by
  intro pre ok w b v seen s hs
  rw [List.append_nil] at ok
  rw [List.flatMap_nil] at seen
  cases seen
  have endOf : Served (script pre) (tape (script pre)) true [] := by
    simpa only [List.append_nil] using Served.supplied (script pre) []
  refine ⟨1,.step ?_ (pop_space hy _ _ _ _ · hs) (.nil _),?_⟩
  · exact ⟨_,_,_,_,_,_,_,_,ok,endOf,rfl,(complete ..).symm⟩
  simp [remains,weight]

theorem grow_external (q : Bits) :
    (live x (h ++ frame q) w s).length ≤
      (live x h (frame q ++ w) s).length + space M := by
  rw [live_length,live_length,List.length_append,List.length_append]
  omega

end GI.LogSquared.Feedback.Stack
end
