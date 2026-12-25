module

public import GIMachine.WindowInput.Range

@[expose] public section

/-!
# Writing the full window

The mask consists of an increasing list of all positions and an all-true
array of the same length. Both include their own end-of-list symbol.
-/

namespace GI.RAM.WindowInput

open Window Stacks

def flag (b : Bool) := Codec.nat.put (if b then 5 else 4)

def flagLoop := Program.loop (.nonempty 2) (.seq (.op (.pop 2))
  (prepend 1 (cell flag true)))

theorem flagLoop_run (n : ℕ) (s : State) (h : s.reg 2 = ones n) :
    RunsTo flagLoop s ((s.set 2 []).set 1 (stream flag (ones n) ++ s.reg 1)) (40*n+1) := by
  induction n generalizing s with
  | zero =>
    rw [ones_zero] at h
    rw [s.set_eq h,ones_zero,stream_nil,List.nil_append,State.set_id,Nat.mul_zero]
    exact (Executes.loop_stop (by simp [Test.eval,h])).within
  | succ n ih =>
    rw [ones_succ] at h
    have hs := (Executes.op s (.pop 2)).within.seq
      (prepend_run 1 (cell flag true) _)
    simp only [Op.apply,Op.cost,h,List.tail_cons,State.set_other _ (show 1 ≠ 2 by decide)] at hs
    have he := RunsTo.loop_step (b := .nonempty 2) (by simp [Test.eval,h])
      hs (ih _ (by simp))
    simp only [State.swap_set _ (show 1 ≠ 2 by decide),State.set_set,State.set_here] at he
    rw [ones_add,stream_append,show ones 1 = [true] from rfl,stream_single,List.append_assoc]
    rw [show nodes (prepend 1 (cell flag true)) = 37 from rfl] at he
    exact he.mono (by omega)

def counted (p : Program) := Program.seq (.seq (copy 17 2 4) (nilTag 1)) p

theorem counted_run {α : Type*} (f : α → Bits) (xs : List α) (n cost : ℕ)
    (p : Program) (s : State) (h : s.reg 17 = ones n)
    (h₂ : s.reg 2 = []) (h₄ : s.reg 4 = [])
    (run : let u := (s.set 2 (ones n)).set 1 (Codec.nat.put 10 ++ s.reg 1)
           RunsTo p u ((u.set 2 []).set 1 (stream f xs ++ u.reg 1)) cost) :
    RunsTo (counted p) s (s.set 1 (tagged 10 f xs ++ s.reg 1)) (13*n+28+cost) := by
  have hc := (copy_exec s (show 17 ≠ 2 by decide) (show 17 ≠ 4 by decide)
    (by decide) h₄).within.seq (nilTag_run 1 _)
  rw [h,ones_length,h₂,List.append_nil,State.set_other _ (show 1 ≠ 2 by decide)] at hc
  have he := hc.seq run
  simp only [State.swap_set _ (show 1 ≠ 2 by decide), State.set_set,State.set_here,
    State.set_eq _ h₂] at he
  rw [joined,List.append_assoc]
  exact he.mono (by omega)

def maskBits (n : ℕ) := tagged 10 numeral (List.range n) ++ tagged 10 flag (ones n)

def encodeMask := Program.seq (counted flagLoop) (counted rangeLoop)

theorem encodeMask_run (n : ℕ) (s : State) (h : s.reg 17 = ones n)
    (h₂ : s.reg 2 = []) (hd : emptyDigits s) :
    RunsTo encodeMask s (s.set 1 (maskBits n ++ s.reg 1)) (160*(n+1)^3) := by
  have hf := counted_run flag (ones n) n (40*n+1) flagLoop s h h₂ hd.2.1
    (flagLoop_run n _ (by simp))
  have he := hf.seq (counted_run numeral (List.range n) n _ rangeLoop _ (by simp [h])
    (by simp [h₂]) (by simp [hd.2.1]) (rangeLoop_run n _ (by simp) hd))
  rw [State.set_here,State.set_set] at he
  rw [maskBits,List.append_assoc]
  refine he.mono ?_
  ring_nf
  omega

end GI.RAM.WindowInput
