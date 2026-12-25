module

public import GIMachine.WindowInput.Tags

@[expose] public section

/-!
# Encoding the entries of an array in reverse order

Each resident label starts at one. Removing one bit gives precisely the
zero-based index required by the closed procedure. The loop uses the
array dimension and leaves any unrelated data behind the row untouched.
-/

namespace GI.RAM.WindowInput

open Window

def emptyDigits (s : State) :=
  s.reg 3 = [] ∧ s.reg 4 = [] ∧ s.reg 5 = [] ∧ s.reg 6 = []

def encodeLabel := Program.seq (.seq (readUnary 1 3) (.op (.pop 3)))
  (.seq (writeNumber 14) (consTag 14))

theorem encodeLabel_run (n : ℕ) (s : State) (w : Bits)
    (h : s.reg 1 = Codec.nat.put (n+1) ++ w) (hd : emptyDigits s) :
    RunsTo encodeLabel s ((s.set 1 w).set 14 (cell numeral n ++ s.reg 14))
      (80*(n+1)^2) := by
  have hr := (readUnary_exec s (show 1 ≠ 3 by decide) _ _ h).seq
    (Executes.op _ (.pop 3))
  rw [hd.1,List.append_nil,Op.apply,State.set_here,ones_succ,List.tail_cons,State.set_set] at hr
  have he := hr.within.seq
    ((writeNumber_run 14 (by decide) n ((s.set 1 w).set 3 (ones n)) (State.set_here ..)
      hd.2.1 hd.2.2.1 hd.2.2.2 (by decide)).seq (consTag_run 14 _))
  simp (disch := decide) only [Op.cost, State.set_here,State.set_other,State.set_set] at he
  rw [State.set_eq _ (show (s.set 1 w).reg 3 = [] from hd.1)] at he
  rw [cell,List.append_assoc]
  exact he.mono (by nlinarith)

def encodeEntries := Program.loop (.nonempty 2) (.seq encodeLabel (.op (.pop 2)))

theorem encodeEntries_run (xs : List ℕ) (n : ℕ) (hx : ∀ x ∈ xs, x < n)
    (s : State) (w : Bits) (h : s.reg 1 = labels xs ++ w) (hd : emptyDigits s)
    (hc : s.reg 2 = ones xs.length) :
    RunsTo encodeEntries s (((s.set 1 w).set 2 []).set 14
      (stream numeral xs.reverse ++ s.reg 14)) (83*(n+1)^2 * xs.length + 1) := by
  induction xs generalizing s with
  | nil =>
    change s.reg 1 = w at h
    change s.reg 2 = [] at hc
    simp only [List.reverse_nil,stream_nil,List.nil_append,State.set_eq _ h,State.set_eq _ hc,
      State.set_id,List.length_nil,Nat.mul_zero,Nat.zero_add]
    exact (Executes.loop_stop (by simp [Test.eval,hc])).within
  | cons x xs ih =>
    change s.reg 1 = (Codec.nat.put (x+1) ++ labels xs) ++ w at h
    rw [List.append_assoc] at h
    rw [List.length_cons,ones_succ] at hc
    have hs := (encodeLabel_run x s _ h hd).seq (Executes.op _ (.pop 2)).within
    simp (disch := decide) only [Op.apply,Op.cost,State.set_other,hc,List.tail_cons] at hs
    have he := RunsTo.loop_step (b := .nonempty 2) (by simp [Test.eval,hc]) hs
      (ih (fun a ha => hx a (List.mem_cons_of_mem _ ha)) _ (by simp) hd (by simp))
    simp (disch := decide) only [State.set_here,set_order,State.set_set] at he
    rw [List.reverse_cons,stream_append,stream_single,List.append_assoc,List.length_cons,
      Nat.mul_succ]
    refine he.mono ?_
    have hle := Nat.pow_le_pow_left (Nat.add_le_add_right (hx _ (List.mem_cons_self ..)).le 1) 2
    have : 0 < (n+1)^2 := by positivity
    omega

end GI.RAM.WindowInput
