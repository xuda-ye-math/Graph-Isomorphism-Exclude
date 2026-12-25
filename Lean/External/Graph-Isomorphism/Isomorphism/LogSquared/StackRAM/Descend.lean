module

public import Isomorphism.LogSquared.StackRAM.External

@[expose] public section

/-!
# A suspended subcall consumes no answers from its parent's future

Splitting a served prefix is done before launching the child.
In the interrupted case the rest of the local log is never read.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.Stack

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.Driver (frame)

variable {R : Rule} {M n : ℕ} {x y h w s v : Bits} {b : Bool} {l : List Call}

theorem descend {e : Call} (ih : Running R M x y l) (he : e.child = true)
    (child : Executes R M e.arg e.reply e.log e.cost) : Running R M x y (e :: l) := by
  intro pre ok w b v seen s hs
  rw [List.flatMap_cons] at seen
  obtain ⟨c,u,first,more,pause⟩ := seen.split
  let h := tape (script pre)
  have ask : Tick R (live x h w s) (live e.arg [] w (save x h s)) := by
    have a := issue (w := w) (s := s) ok
    rw [he] at a
    exact a
  obtain ⟨i,run,paid⟩ := child.2 first (save x h s) (.inr ⟨x,h,s,rfl⟩)
  have init := Walk.step ask (fun _ => push_space _ child.1 _ _ _ _) run
  rw [weight_cons]
  cases c with
  | false =>
    obtain ⟨rfl,rfl⟩ := pause rfl
    refine ⟨i+1,init,?_⟩
    simp only [remains,ite_eq_right Bool.false_ne_true] at paid ⊢
    omega
  | true =>
    obtain ⟨j,after,budget⟩ := ih (pre ++ [e]) (next_call e ok) (more rfl) s hs
    rw [extend_tape] at after
    change Walk _ _ _ (finish e.reply u (save x h s)) _ at init
    rw [pop] at init
    refine ⟨i+1+j,init.append after,?_⟩
    change i + 1 + u.length ≤ _ at paid
    omega

theorem running (hy : y.length ≤ M) (good : ∀ e ∈ l, Ready R M e) : Running R M x y l := by
  induction l with
  | nil => exact finished hy
  | cons e l ih =>
    have ok := good e (List.mem_cons_self ..)
    have tail := ih fun z hz => good z (List.mem_cons_of_mem _ hz)
    cases h : e.child with
    | false => exact external tail h (ok.2 h).1
    | true => exact descend tail h (ok.1 h)

theorem execute (ok : R x (script l) y) (hx : x.length ≤ M) (hy : y.length ≤ M)
    (good : ∀ e ∈ l, Ready R M e) (hn : n = 1 + weight l) :
    Executes R M x y (l.flatMap Call.log) n := by
  refine ⟨hx,?_⟩
  intro w b v seen s hs
  obtain ⟨t,h,paid⟩ := running hy good [] ok seen s hs
  exact ⟨t,h,by omega⟩

end GI.LogSquared.Feedback.Stack
end
