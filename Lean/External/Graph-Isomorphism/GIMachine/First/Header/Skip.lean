module

public import GIMachine.First.Request.Keep
public import GIMachine.Encoding.Access

@[expose] public section

/-!
# A linear scan of the paired header

The scan skips the two unary dimensions and the exact number of fields
in each paired permutation. The suffix can be an arbitrary matrix.
-/

namespace GI.RAM.First.Header

open Request Window

variable {p x : ℕ}

def skipPerm := Program.seq (readUnary 0 3) (skipFields 0 3)

theorem skipPerm_run (g : Window.Table p) (w : Bits) (s : State)
    (h : s.reg 0 = (Codec.permutation p).put g ++ w) (h₃ : s.reg 3 = []) :
    RunsTo skipPerm s (s.set 0 w) (8*((Codec.permutation p).put g).length) := by
  let ys := (List.ofFn (⇑g)).map fun i => i.val + 1
  have hl : ys.length = p := by simp [ys]
  have hw : (Codec.permutation p).put g = Codec.nat.put p ++ fields ys :=
    permutation_fields g
  rw [hw,List.append_assoc] at h
  have hc := readUnary_exec s (show 0 ≠ 3 by decide) p _ h
  rw [h₃,List.append_nil] at hc
  have hr := hc.seq (skipFields_exec _ (show 0 ≠ 3 by decide) ys w (by simp) (by simp [hl]))
  rw [State.swap_set _ (show 3 ≠ 0 by decide),State.set_set,State.set_set,
    State.set_eq _ (show (s.set 0 w).reg 3 = [] from h₃)] at hr
  rw [hw,List.length_append,Codec.nat_length]
  exact hr.within.mono (by omega)

def skipPair := Program.seq skipPerm skipPerm

theorem skipPair_run (g : Window.Table p × Window.Table x) (w : Bits) (s : State)
    (h : s.reg 0 = pairBits g ++ w) (h₃ : s.reg 3 = []) :
    RunsTo skipPair s (s.set 0 w) (8*(pairBits g).length+1) := by
  rw [pairBits,List.append_assoc] at h
  have hr := (skipPerm_run g.1 _ s h h₃).seq
    (skipPerm_run g.2 w _ (State.set_here ..) h₃)
  rw [State.set_set] at hr
  exact hr.mono (by rw [pairBits,List.length_append]; omega)

def loop := Program.loop (.nonempty 2) (.seq skipPair (.op (.pop 2)))

theorem loop_run (ps : List (Window.Table p × Window.Table x)) (w : Bits) (s : State)
    (h : s.reg 0 = pairs ps ++ w) (hc : s.reg 2 = ones ps.length) (h₃ : s.reg 3 = []) :
    RunsTo loop s ((s.set 0 w).set 2 []) (8*(pairs ps).length+4*ps.length+1) := by
  induction ps generalizing s with
  | nil =>
    change s.reg 0 = w at h
    change s.reg 2 = [] at hc
    rw [State.set_eq _ h,State.set_eq _ hc]
    exact (Executes.loop_stop (by simp [Test.eval,hc])).within
  | cons g ps ih =>
    change s.reg 0 = (pairBits g ++ pairs ps) ++ w at h
    rw [List.append_assoc] at h
    rw [List.length_cons,ones_succ] at hc
    have ht := (skipPair_run g _ s h h₃).seq (Executes.op _ (.pop 2)).within
    simp (disch := decide) only [Op.apply,Op.cost,State.set_other,hc,List.tail_cons] at ht
    have hr := RunsTo.loop_step (b := .nonempty 2) (by simp [Test.eval,hc]) ht
      (ih _ (by simp) (by simp) h₃)
    rw [State.swap_set _ (show 2 ≠ 0 by decide),State.set_set,State.set_set] at hr
    refine hr.mono ?_
    simp only [pairs,List.flatMap_cons,List.length_append,List.length_cons]
    omega

def scan := Program.seq (.seq (skipUnary 0) (skipUnary 0)) (.seq (readUnary 0 2) loop)

theorem scan_run (ps : List (Window.Table p × Window.Table x)) (w : Bits) (s : State)
    (h : s.reg 0 = header ps ++ w) (h₂ : s.reg 2 = []) (h₃ : s.reg 3 = []) :
    RunsTo scan s (s.set 0 w) (8*(header ps).length) := by
  simp only [header,List.append_assoc] at h
  have hh := (skipUnary_exec s p _ h).seq (skipUnary_exec _ x _ (State.set_here ..))
  rw [State.set_set] at hh
  have hr := (readUnary_exec (s.set 0 (Codec.nat.put ps.length ++ (pairs ps ++ w)))
    (show 0 ≠ 2 by decide) ps.length _ (State.set_here ..))
  rw [State.set_other _ (show 2 ≠ 0 by decide),h₂,List.append_nil,State.set_set] at hr
  have hu := hh.within.seq (hr.within.seq (loop_run ps w _ (by simp) (by simp) h₃))
  rw [State.swap_set _ (show 2 ≠ 0 by decide),State.set_set,State.set_set,
    State.set_eq _ (show (s.set 0 w).reg 2 = [] from h₂)] at hu
  refine hu.mono ?_
  simp only [header,List.length_append,Codec.nat_length]
  omega

end GI.RAM.First.Header
