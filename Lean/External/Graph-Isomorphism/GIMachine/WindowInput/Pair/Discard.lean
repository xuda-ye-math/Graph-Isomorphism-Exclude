module

public import GIMachine.Window.Generators
public import GIMachine.Encoding.Access

@[expose] public section

/-!
# Advancing past the cover and denominator

Only the two supplied cosets determine the full-window request. Traversal
of both leading generator lists pays for every bit it consumes and leaves
the cost independent of the uninspected tail.
-/

namespace GI.RAM.WindowInput.Pair

open Window

def dropTable := Program.seq (readUnary 0 2) (skipFields 0 2)

variable {n : ℕ}

theorem dropTable_run (p : Table n) (w : Bits) (s : State)
    (h : s.reg 0 = (Codec.permutation n).put p ++ w) (he : s.reg 2 = []) :
    RunsTo dropTable s (s.set 0 w) (10*(n+1)^2) := by
  let vals := (List.ofFn (⇑p)).map fun x => x.val+1
  have hp : (Codec.permutation n).put p = Codec.nat.put n ++ fields vals := permutation_fields p
  rw [hp,List.append_assoc] at h
  have hc := readUnary_exec s (show 0 ≠ 2 by decide) n _ h
  rw [he,List.append_nil] at hc
  have hl : vals.length = n := by simp [vals]
  have hr := hc.seq (skipFields_exec _ (show 0 ≠ 2 by decide)
    vals w (by simp) (by simp [hl]))
  rw [State.swap_set _ (show 2 ≠ 0 by decide), State.set_set, State.set_set,
    State.set_eq _ (show (s.set 0 w).reg 2 = [] from he),hl] at hr
  refine hr.within.mono ?_
  have hx := table_length p
  rw [hp,List.length_append,Codec.nat_length] at hx
  nlinarith

def dropRecords := Program.loop (.nonempty 15) (.seq dropTable (.op (.pop 15)))

theorem dropRecords_run (ps : List (Table n)) (w : Bits) (s : State)
    (h : s.reg 0 = records ps ++ w) (he : s.reg 2 = []) (hc : s.reg 15 = ones ps.length) :
    RunsTo dropRecords s ((s.set 0 w).set 15 []) (13*(n+1)^2*ps.length+1) := by
  induction ps generalizing s with
  | nil =>
    change s.reg 0 = w at h
    change s.reg 15 = [] at hc
    rw [s.set_eq h,s.set_eq hc,List.length_nil,Nat.mul_zero]
    exact (Executes.loop_stop (by simp [Test.eval,hc])).within
  | cons p ps ih =>
    change s.reg 0 = ((Codec.permutation n).put p ++ records ps) ++ w at h
    rw [List.append_assoc] at h
    rw [List.length_cons,ones_succ] at hc
    have hs := (dropTable_run p _ s h he).seq (Executes.op _ (.pop 15)).within
    simp only [Op.apply,Op.cost,State.set_other _ (show 15 ≠ 0 by decide),hc,List.tail_cons] at hs
    have hr := RunsTo.loop_step (b := .nonempty 15) (by simp [Test.eval,hc]) hs
      (ih _ (by simp) he (by simp))
    rw [State.swap_set _ (show 15 ≠ 0 by decide),State.set_set,State.set_set] at hr
    rw [List.length_cons,Nat.mul_succ]
    exact hr.mono (by have : 0 < (n+1)^2 := by positivity
                      omega)

def dropList := Program.seq (readUnary 0 15) dropRecords

theorem dropList_run (ps : List (Table n)) (w : Bits) (s : State)
    (h : s.reg 0 = (Codec.permutation n).list.put ps ++ w)
    (he : s.reg 2 = []) (hf : s.reg 15 = []) :
    RunsTo dropList s (s.set 0 w) (17*(n+1)^2*ps.length+5) := by
  change s.reg 0 = (Codec.nat.put ps.length ++ records ps) ++ w at h
  rw [List.append_assoc] at h
  have hc := readUnary_exec s (show 0 ≠ 15 by decide) _ _ h
  rw [hf,List.append_nil] at hc
  have hr := hc.within.seq (dropRecords_run ps w _ (by simp) he (by simp))
  rw [State.swap_set _ (show 15 ≠ 0 by decide),State.set_set,State.set_set,
    State.set_eq _ (show (s.set 0 w).reg 15 = [] from hf)] at hr
  refine hr.mono ?_
  ring_nf
  omega

end GI.RAM.WindowInput.Pair
