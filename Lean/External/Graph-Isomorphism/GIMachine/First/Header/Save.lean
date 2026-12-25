module

public import GIMachine.First.Header.Skip

@[expose] public section

/-!
# Retaining a reversed copy of the paired header

The returned table kernel can output only a list of permutations.
The caller keeps this header across the entire dialogue and attaches
it to that list with a single transfer.
-/

namespace GI.RAM.First.Header

open Request Window

variable {p x : ℕ}

def duplicate := Program.seq (distribute 0 1 29) (.seq (copy 1 2 5) (transfer 2 0))

theorem duplicate_run (b : Bits) (s : State) (h : s.reg 0 = b)
    (h₁ : s.reg 1 = []) (h₂ : s.reg 2 = []) (h₅ : s.reg 5 = []) (h₂₉ : s.reg 29 = []) :
    RunsTo duplicate s ((s.set 1 b.reverse).set 29 b.reverse) (26*b.length+7) := by
  have hd := distribute_exec s (show 0 ≠ 1 by decide) (show 0 ≠ 29 by decide) (by decide) b h
  rw [h₁,h₂₉,List.append_nil] at hd
  let u := ((s.set 0 []).set 1 b.reverse).set 29 b.reverse
  have hc := copy_exec u (show 1 ≠ 2 by decide) (show 1 ≠ 5 by decide) (by decide) h₅
  simp only [u,State.set_other _ (show 1 ≠ 29 by decide),State.set_here,
    State.set_other _ (show 2 ≠ 29 by decide),State.set_other _ (show 2 ≠ 1 by decide),
    State.set_other _ (show 2 ≠ 0 by decide),h₂,List.append_nil,List.length_reverse] at hc
  have hr := hd.seq (hc.seq (transfer_exec _ (show 2 ≠ 0 by decide) b.reverse (State.set_here ..)))
  simp (disch := decide) only [State.set_here,State.set_other,State.set_set,List.reverse_reverse,
    List.append_nil,List.length_reverse] at hr
  rw [State.set_eq _ (show u.reg 2 = [] from h₂)] at hr
  rw [State.swap_set _ (show 29 ≠ 0 by decide),State.swap_set _ (show 1 ≠ 0 by decide),
    State.set_set,State.set_eq _ h] at hr
  exact hr.within.mono (by omega)

def trim := Program.seq scan (cancel 0 29)

theorem trim_run (ps : List (Window.Table p × Window.Table x)) (w : Bits) (s : State)
    (h : s.reg 0 = header ps ++ w) (h₂ : s.reg 2 = []) (h₃ : s.reg 3 = [])
    (h₂₉ : s.reg 29 = (header ps ++ w).reverse) :
    RunsTo trim s ((s.set 0 []).set 29 (header ps).reverse)
      (8*(header ps).length+4*w.length+2) := by
  have hs := (scan_run ps w s h h₂ h₃).seq (cancel_bits w _ (State.set_here ..)).within
  rw [State.set_set,State.set_other _ (show 29 ≠ 0 by decide),h₂₉,List.reverse_append] at hs
  rw [show (w.reverse ++ (header ps).reverse).drop w.length = (header ps).reverse by
    simpa only [List.length_reverse] using
      List.drop_left (l₁ := w.reverse) (l₂ := (header ps).reverse)] at hs
  exact hs.mono (by omega)

def save := Program.seq (.seq duplicate trim) (transfer 1 0)

theorem save_run (ps : List (Window.Table p × Window.Table x)) (w : Bits) (s : State)
    (h : s.reg 0 = header ps ++ w) (h₁ : s.reg 1 = []) (h₂ : s.reg 2 = [])
    (h₃ : s.reg 3 = []) (h₅ : s.reg 5 = []) (h₂₉ : s.reg 29 = []) :
    RunsTo save s (s.set 29 (header ps).reverse) (39*(header ps ++ w).length+12) := by
  let b := header ps ++ w
  let u := (s.set 1 b.reverse).set 29 b.reverse
  have hs := (duplicate_run _ s h h₁ h₂ h₅ h₂₉).seq
    (trim_run ps w u h h₂ h₃ (State.set_here ..))
  have hr := hs.seq (transfer_exec _ (show 1 ≠ 0 by decide) b.reverse (by simp [u])).within
  simp (disch := decide) only [u,b,State.set_other,State.set_here,
    List.reverse_reverse,List.length_reverse,List.append_nil] at hr
  rw [State.swap_set _ (show 29 ≠ 0 by decide),State.set_set,
    State.swap_set _ (show 29 ≠ 1 by decide),State.swap_set _ (show 0 ≠ 1 by decide),
    State.set_set,State.set_eq _ h₁] at hr
  simp (disch := decide) only [set_order,State.set_set,State.set_eq _ h] at hr
  exact hr.mono (by rw [List.length_append]; omega)

theorem reattach (u v : Bits) (s : State) (h₂₉ : s.reg 29 = []) :
    RunsTo (transfer 29 0) ((s.set 29 u.reverse).set 0 v) (s.set 0 (u ++ v))
      (5*u.length+1) := by
  have hr := transfer_exec ((s.set 29 u.reverse).set 0 v) (show 29 ≠ 0 by decide)
    u.reverse (by simp)
  rw [State.set_here,State.swap_set _ (show 0 ≠ 29 by decide),State.set_set,
    State.set_set,State.set_eq _ h₂₉,List.reverse_reverse,List.length_reverse] at hr
  exact hr.within

end GI.RAM.First.Header
