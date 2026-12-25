module

public import GIMachine.WindowInput.Shift

@[expose] public section

/-!
# Converting a generator coset

The local packet places the generator list before the shift. Prepending
the fields in input order writes the group data in the order expected by
the string procedure. The original degree remains available for the mask.
-/

namespace GI.RAM.WindowInput

open Window

variable {n : ℕ} (ps : List (Table n)) (p : Table n)

def groupBits := both p ++ (numeral n ++ tagged 10 both ps)

def convertCoset := Program.seq encodeList (.seq insertDegree encodeShift)

theorem convertCoset_run (w : Bits) (s : State)
    (h : s.reg 0 = (Codec.permutation n).list.put ps ++
      ((Codec.permutation n).put p ++ w)) (hd : emptyList s) (hc : s.reg 17 = ones n) :
    RunsTo convertCoset s ((s.set 0 w).set 1 (groupBits ps p ++ s.reg 1))
      (900*(n+1)^4*(ps.length+1)) := by
  have he := (encodeList_run ps _ s h hd).seq
    ((insertDegree_run n ((s.set 0 ((Codec.permutation n).put p ++ w)).set 1
      (tagged 10 both ps ++ s.reg 1)) (by simp [hc]) hd.1.2.1).seq
      (encodeShift_run p w _ (by simp) hd))
  simp (disch := decide) only [set_order,State.set_here,State.set_set] at he
  rw [groupBits,List.append_assoc,List.append_assoc]
  refine he.mono ?_
  ring_nf
  omega

def convertGroup := Program.seq (readUnary 0 17) convertCoset

theorem convertGroup_run (w : Bits) (s : State)
    (h : s.reg 0 = Codec.nat.put n ++ ((Codec.permutation n).list.put ps ++
      ((Codec.permutation n).put p ++ w))) (hd : emptyList s) (h₁₇ : s.reg 17 = []) :
    RunsTo convertGroup s (((s.set 0 w).set 1 (groupBits ps p ++ s.reg 1)).set 17 (ones n))
      (910*(n+1)^4*(ps.length+1)) := by
  have hr := readUnary_exec s (show 0 ≠ 17 by decide) _ _ h
  rw [h₁₇,List.append_nil] at hr
  have he := hr.within.seq (convertCoset_run ps p w _ (by simp) hd (by simp))
  simp (disch := decide) only [set_order,State.set_other,State.set_set] at he
  rw [State.swap_set _ (show 17 ≠ 1 by decide)] at he
  refine he.mono ?_
  ring_nf
  omega

end GI.RAM.WindowInput
