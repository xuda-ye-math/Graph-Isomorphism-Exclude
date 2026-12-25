module

public import GIMachine.Window.List
public import GIMachine.Window.Representative

@[expose] public section

/-!
# Decoding the option of a generator coset

After the common prefix of the two tags, the next bit selects the
empty answer or the two-step parser. The representative is written
first so the generator list appears before it on the output stack.
-/

namespace GI.RAM.Window

variable {n : ℕ}

def absent := Program.seq dropBit (.op (.push 1 false))

def present := Program.seq (.seq (.seq dropTwo heading) readGens) (.op (.push 1 true))

def readReply := Program.seq (dropPrefix 8) (.branch (.top 0) present absent)

theorem absent_run (s : State) (w : Bits)
    (h : s.reg 0 = Codec.nat.put 8 ++ w) :
    RunsTo readReply s ((s.set 0 w).set 1 (false :: s.reg 1)) 22 := by
  have he := (dropCode_stop 8 w s h).seq
    (Executes.choose_no (b := .top 0) (p := present) (by simp [Test.eval])
      ((dropBit_run false w _ (State.set_here ..)).seq (Executes.op _ (.push 1 false))))
  simp (disch := decide) only [Op.apply,Op.cost,State.set_set,State.set_other] at he
  exact he.within

def fields (p : Table n) (ps : List (Table n)) :=
  both p ++ (numeral n ++ tagged 10 both ps)

def packet (p : Table n) (ps : List (Table n)) :=
  (Codec.permutation n).list.put ps ++ (Codec.permutation n).put p⁻¹

theorem present_run (p : Table n) (ps : List (Table n)) (s : State) (w : Bits)
    (h : s.reg 0 = true :: false :: (fields p ps ++ w)) (hd : ready s) :
    RunsTo present s ((s.set 0 w).set 1 (true :: (packet p ps ++ s.reg 1)))
      (306*(n+1)^3 + 300*(n+1)^3 * ps.length + 39) := by
  rw [fields,List.append_assoc,List.append_assoc] at h
  have he := (((dropTwo_run _ _ _ s h).within.seq
    (heading_run p _ _ (State.set_here ..) hd.1 hd.2.1)).seq
      (readGens_run ps w _ (by simp) hd)).seq (Executes.op _ (.push 1 true)).within
  simp (disch := decide) only [Op.cost,Op.apply,set_order,State.set_set,State.set_here,
    State.set_other] at he
  rw [packet,List.append_assoc]
  exact he.mono (by omega)

theorem readReply_some (p : Table n) (ps : List (Table n)) (s : State) (w : Bits)
    (h : s.reg 0 = Codec.nat.put 9 ++ (fields p ps ++ w)) (hd : ready s) :
    RunsTo readReply s ((s.set 0 w).set 1 (true :: (packet p ps ++ s.reg 1)))
      (306*(n+1)^3 + 300*(n+1)^3 * ps.length + 58) := by
  have he := (dropCode_more 8 _ s h).within.seq
    (RunsTo.choose_yes (b := .top 0) (q := absent) (by simp [Test.eval])
      (present_run p ps _ w (State.set_here ..) hd))
  rw [State.set_set,State.set_other _ (show 1 ≠ 0 by decide)] at he
  exact he.mono (by omega)

theorem conversion_bound (m : ℕ) (h : m ≤ 2*n*(2*n)) :
    306*(n+1)^3 + 300*(n+1)^3 * m + 58 ≤ 1200*(n+1)^5 := by
  have hu := Nat.mul_le_mul_left (300*(n+1)^3) h
  ring_nf at hu ⊢
  omega

end GI.RAM.Window
