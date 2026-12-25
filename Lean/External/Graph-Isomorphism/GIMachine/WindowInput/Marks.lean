module

public import GIMachine.WindowInput.Tags

@[expose] public section

/-!
# Reading the mark vector once

A raw bit becomes a zero or a one in the serialized natural array.
Register seventeen counts the remaining bits, so zeros in the vector
are never treated as end markers.
-/

namespace GI.RAM.WindowInput

open Window Stacks GraphIso.TM

def marks (xs : Bits) := (xs.map Bool.toNat).reverse

theorem marks_cons (b : Bool) (xs : Bits) :
    marks (b::xs) = marks xs ++ [b.toNat] := by
  rw [marks,marks,List.map_cons,List.reverse_cons]

theorem marks_length (xs : Bits) : (marks xs).length = xs.length := by
  simp [marks]

def mark := Program.branch (.top 0)
  (prepend 14 (cell numeral 1)) (prepend 14 (cell numeral 0))

theorem mark_run (b : Bool) (w : Bits) (s : State) (h : s.reg 0 = b::w) :
    RunsTo mark s (s.set 14 (cell numeral b.toNat ++ s.reg 14)) 36 := by
  have hb (x : Bool) : nodes (prepend 14 (cell numeral x.toNat)) ≤ 35 := by
    cases x
    · rw [Bool.toNat_false,cell,numeral,toBits]
      decide
    · rw [Bool.toNat_true,cell,numeral,toBits,show 1/2 = 0 by decide,toBits]
      decide
  unfold mark
  cases b
  · refine RunsTo.choose_no (n := 35) (s := s) (b := .top 0) (by simp [Test.eval,h]) ?_
    apply RunsTo.mono (prepend_run 14 (cell numeral 0) s)
    exact hb false
  · refine RunsTo.choose_yes (n := 35) (s := s) (b := .top 0) (by simp [Test.eval,h]) ?_
    exact RunsTo.mono (prepend_run 14 (cell numeral 1) s) (hb true)

def markStep := Program.seq mark (.seq (.op (.pop 0)) (.op (.pop 17)))

theorem markStep_run (b : Bool) (xs w : Bits) (s : State) (h : s.reg 0 = (b::xs) ++ w)
    (hc : s.reg 17 = ones (b::xs).length) :
    RunsTo markStep s (((s.set 0 (xs ++ w)).set 14
      (cell numeral b.toNat ++ s.reg 14)).set 17 (ones xs.length)) 40 := by
  rw [List.cons_append] at h
  rw [List.length_cons,ones_succ] at hc
  have he := (mark_run b _ s h).seq
    ((Executes.op _ (.pop 0)).seq (Executes.op _ (.pop 17))).within
  simp (disch := decide) only [Op.apply,Op.cost,State.set_other,h,hc,List.tail_cons,set_order] at he
  exact he

def markLoop := Program.loop (.nonempty 17) markStep

theorem markLoop_run (xs w : Bits) (s : State) (h : s.reg 0 = xs ++ w)
    (hc : s.reg 17 = ones xs.length) :
    RunsTo markLoop s (((s.set 0 w).set 14 (stream numeral (marks xs) ++ s.reg 14)).set 17 [])
      (41*xs.length+1) := by
  induction xs generalizing s with
  | nil =>
    change s.reg 0 = w at h
    change s.reg 17 = [] at hc
    simp only [show marks [] = [] from rfl,stream_nil,List.nil_append,State.set_eq _ h,
      State.set_id,State.set_eq _ hc,List.length_nil,Nat.mul_zero,Nat.zero_add]
    exact (Executes.loop_stop (by simp [Test.eval,hc])).within
  | cons b xs ih =>
    have he := RunsTo.loop_step (b := .nonempty 17) (by simp [Test.eval,hc,ones_succ])
      (markStep_run b xs w s h hc) (ih _ (by simp) (by simp))
    simp (disch := decide) only [State.set_other,State.set_here,set_order,State.set_set] at he
    rw [marks_cons,stream_append,stream_single,List.append_assoc,List.length_cons]
    exact he.mono (by omega)

end GI.RAM.WindowInput
