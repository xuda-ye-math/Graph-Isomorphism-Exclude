module

public import GIMachine.First.Header.Skip

@[expose] public section

/-!
# Separating a list of permutations from a following representative
-/

namespace GI.RAM.First.Sweep

open Window

variable {p : ℕ}

def scan := Program.loop (.nonempty 2) (.seq Header.skipPerm (.op (.pop 2)))

theorem scan_run (ps : List (Window.Table p)) (w : Bits) (s : State)
    (h : s.reg 0 = records ps ++ w) (hc : s.reg 2 = ones ps.length) (h₃ : s.reg 3 = []) :
    RunsTo scan s ((s.set 0 w).set 2 []) (8*(records ps).length+3*ps.length+1) := by
  induction ps generalizing s with
  | nil =>
    change s.reg 0 = w at h
    change s.reg 2 = [] at hc
    rw [State.set_eq _ h,State.set_eq _ hc]
    exact (Executes.loop_stop (by simp [Test.eval,hc])).within
  | cons g ps ih =>
    change s.reg 0 = ((Codec.permutation p).put g ++ records ps) ++ w at h
    rw [List.append_assoc] at h
    rw [List.length_cons,ones_succ] at hc
    have ht := (Header.skipPerm_run g _ s h h₃).seq (Executes.op _ (.pop 2)).within
    simp (disch := decide) only [Op.apply,Op.cost,State.set_other,hc,List.tail_cons] at ht
    have hr := RunsTo.loop_step (b := .nonempty 2) (by simp [Test.eval,hc]) ht
      (ih _ (by simp) (by simp) h₃)
    rw [State.swap_set _ (show 2 ≠ 0 by decide),State.set_set,State.set_set] at hr
    refine hr.mono ?_
    simp only [records,List.flatMap_cons,List.length_append,List.length_cons]
    omega

def skip := Program.seq (readUnary 0 2) scan

theorem skip_run (ps : List (Window.Table p)) (w : Bits) (s : State)
    (h : s.reg 0 = (Codec.permutation p).list.put ps ++ w)
    (h₂ : s.reg 2 = []) (h₃ : s.reg 3 = []) :
    RunsTo skip s (s.set 0 w) (8*((Codec.permutation p).list.put ps).length) := by
  change s.reg 0 = (Codec.nat.put ps.length ++ records ps) ++ w at h
  rw [List.append_assoc] at h
  have hr := readUnary_exec s (show 0 ≠ 2 by decide) ps.length _ h
  rw [h₂,List.append_nil] at hr
  have hu := hr.within.seq (scan_run ps w _ (by simp) (by simp) h₃)
  rw [State.swap_set _ (show 2 ≠ 0 by decide),State.set_set,State.set_set,
    State.set_eq _ (show (s.set 0 w).reg 2 = [] from h₂)] at hu
  refine hu.mono ?_
  change _ ≤ 8*(Codec.nat.put ps.length ++ records ps).length
  rw [List.length_append,Codec.nat_length]
  omega

end GI.RAM.First.Sweep
