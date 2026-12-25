module

public import GIMachine.First.Sweep.List

@[expose] public section

/-!
# Discarding the final representative

After skipping the encoded list on the original stack, its remaining
suffix determines how many bits must be discarded on a reverse copy.
-/

namespace GI.RAM.First.Sweep

open Window

variable {p : ℕ}

def reverse := Program.seq (copy 0 1 2) (transfer 1 29)

theorem reverse_run (s : State) (h₁ : s.reg 1 = []) (h₂ : s.reg 2 = [])
    (h₂₉ : s.reg 29 = []) :
    RunsTo reverse s (s.set 29 (s.reg 0).reverse) (18*(s.reg 0).length+5) := by
  have hs := copy_exec s (show 0 ≠ 1 by decide) (show 0 ≠ 2 by decide) (by decide) h₂
  rw [h₁,List.append_nil] at hs
  have hr := hs.seq (transfer_exec _ (show 1 ≠ 29 by decide) _ (State.set_here ..))
  rw [State.set_set,State.set_eq _ h₁,State.set_other _ (show 29 ≠ 1 by decide),
    h₂₉,List.append_nil] at hr
  exact hr.within.mono (by omega)

def trim := Program.seq skip (cancel 0 29)

theorem trim_run (ps : List (Window.Table p)) (w : Bits) (s : State)
    (h : s.reg 0 = (Codec.permutation p).list.put ps ++ w) (h₂ : s.reg 2 = [])
    (h₃ : s.reg 3 = []) (h₂₉ : s.reg 29 = (s.reg 0).reverse) :
    RunsTo trim s ((s.set 0 []).set 29 ((Codec.permutation p).list.put ps).reverse)
      (8*(s.reg 0).length+2) := by
  have hs := (skip_run ps w s h h₂ h₃).seq
    (Request.cancel_bits w _ (State.set_here ..)).within
  rw [State.set_set,State.set_other _ (show 29 ≠ 0 by decide),h₂₉,h,List.reverse_append] at hs
  rw [show (w.reverse ++ ((Codec.permutation p).list.put ps).reverse).drop w.length =
      ((Codec.permutation p).list.put ps).reverse by
      simpa only [List.length_reverse] using
        List.drop_left (l₁ := w.reverse) (l₂ := ((Codec.permutation p).list.put ps).reverse)] at hs
  exact hs.mono (by rw [h,List.length_append]; omega)

def takeList := Program.seq reverse (.seq trim (transfer 29 0))

theorem takeList_run (ps : List (Window.Table p)) (w : Bits) (s : State)
    (h : s.reg 0 = (Codec.permutation p).list.put ps ++ w)
    (h₁ : s.reg 1 = []) (h₂ : s.reg 2 = []) (h₃ : s.reg 3 = []) (h₂₉ : s.reg 29 = []) :
    RunsTo takeList s (s.set 0 ((Codec.permutation p).list.put ps))
      (31*(s.reg 0).length+10) := by
  have hv := reverse_run s h₁ h₂ h₂₉
  have ht := trim_run ps w (s.set 29 (s.reg 0).reverse) h h₂ h₃ (State.set_here ..)
  have hr := hv.seq (ht.seq (transfer_exec _ (show 29 ≠ 0 by decide)
    _ (State.set_here ..)).within)
  simp (disch := decide) only [State.set_other,State.set_here,State.set_set,List.reverse_reverse,
    List.length_reverse,List.append_nil] at hr
  rw [State.swap_set _ (show 29 ≠ 0 by decide),State.set_set,
    State.swap_set _ (show 0 ≠ 29 by decide),State.set_set,State.set_eq _ h₂₉] at hr
  exact hr.mono (by rw [h,List.length_append]; omega)

end GI.RAM.First.Sweep
