module

public import Isomorphism.LogSquared.StackRAM.State

@[expose] public section

/-!
# Bit formulas for suspension, resumption and external input
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.Stack

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.Driver (frame)

variable {α : Type} {Γ : Formula.Context α} {x h w s q r : α → Bits}

theorem save_word (hx : Word Γ x) (hh : Word Γ h) (hs : Word Γ s) :
    Word Γ (fun i => save (x i) (h i) (s i)) :=
  (Fields.frame_word hx).append ((Fields.frame_word hh).append hs)

theorem live_word (hx : Word Γ x) (hh : Word Γ h) (hw : Word Γ w) (hs : Word Γ s) :
    Word Γ (fun i => live (x i) (h i) (w i) (s i)) :=
  (Word.bit Γ false).append (save_word hx hh ((Fields.frame_word hw).append hs))

theorem finish_word (hy : Word Γ r) (hw : Word Γ w) (hs : Word Γ s) :
    Word Γ (fun i => finish (r i) (w i) (s i)) :=
  hs.iteEmpty ((Word.bit Γ true).append ((Word.bit Γ false).append
    ((Fields.frame_word hy).append hw))) (live_word (Fields.first_word hs)
      ((Fields.first_word (Fields.skip_word hs)).append (Fields.frame_word hy))
      hw (Fields.skip_word (Fields.skip_word hs)))

theorem send_word (hx : Word Γ x) (hh : Word Γ h) (hw : Word Γ w) (hs : Word Γ s)
    (hq : Word Γ q) : Word Γ (fun i => send (x i) (h i) (w i) (s i) (q i)) :=
  hq.iteTop (live_word (hq.drop (Num.const Γ 1)) (Word.const Γ []) hw
      (save_word hx hh hs))
    (hw.iteEmpty ((Word.bit Γ true).append ((Word.bit Γ true).append
      (hq.drop (Num.const Γ 1))))
      (live_word hx (hh.append (Fields.frame_word (Fields.first_word hw)))
        (Fields.skip_word hw) hs))

theorem move_word (hx : Word Γ x) (hh : Word Γ h) (hw : Word Γ w) (hs : Word Γ s)
    (hr : Word Γ r) : Word Γ (fun i => move (x i) (h i) (w i) (s i) (r i)) :=
  hr.iteTop (send_word hx hh hw hs (hr.drop (Num.const Γ 1)))
    (finish_word (Fields.first_word (hr.drop (Num.const Γ 1))) hw hs)

theorem read_live (h0 : Word Γ (fun i => live (x i) (h i) (w i) (s i))) :
    Word Γ x ∧ Word Γ h ∧ Word Γ w ∧ Word Γ s := by
  obtain ⟨hx,t⟩ := Fields.split (w := x) (tail := fun i =>
    frame (h i) ++ (frame (w i) ++ s i)) (h0.drop (Num.const Γ 1))
  obtain ⟨hh,u⟩ := Fields.split t
  exact ⟨hx,hh,Fields.split u⟩

end GI.LogSquared.Feedback.Stack
end
