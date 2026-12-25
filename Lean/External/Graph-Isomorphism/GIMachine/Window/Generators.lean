module

public import GIMachine.Window.Table

@[expose] public section

/-!
# Generator list traversal

The temporary stack in register seven holds whole reversed records.
Moving it back once restores both generator order and bit order.
-/

namespace GI.RAM.Window

variable {n : ℕ}

def genStep := Program.seq dropTwo (.seq forward
  (.seq (.op (.push 8 true)) (dropPrefix 10)))

theorem gen_step (p : Table n) (w : Bits) (s : State)
    (h : s.reg 0 = true :: false :: (both p ++ (ones 10 ++ w))) (hd : clean s) :
    RunsTo genStep s (((s.set 0 w).set 7
      (((Codec.permutation n).put p).reverse ++ s.reg 7)).set 8 (true::s.reg 8))
      (280*(n+1)^3) := by
  have he := (dropTwo_run _ _ _ s h).within.seq
    ((forward_run p _ _ (State.set_here ..) hd).seq
      ((Executes.op _ (.push 8 true)).within.seq
        (dropPrefix_run 10 w _ (by simp [Op.apply])).within))
  simp (disch := decide) only [Op.cost,Op.apply,set_order,State.set_set,State.set_other] at he
  refine he.mono ?_
  have : 0 < (n+1)^3 := by positivity
  omega

def genLoop := Program.loop (.top 0) genStep

def records (ps : List (Table n)) := ps.flatMap (Codec.permutation n).put

theorem records_bound (ps : List (Table n)) :
    (records ps).length ≤ ps.length * (n+1)^2 := by
  induction ps with
  | nil => simp [records]
  | cons p ps ih =>
    rw [records,List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (table_length p)

theorem gen_loop (ps : List (Table n)) (w : Bits) (s : State)
    (h : s.reg 0 = chunks 10 both ps ++ w) (hd : clean s) :
    RunsTo genLoop s (((s.set 0 (false::w)).set 7
      ((records ps).reverse ++ s.reg 7)).set 8 (ones ps.length ++ s.reg 8))
      (281*(n+1)^3 * ps.length + 1) := by
  induction ps generalizing s with
  | nil =>
    change s.reg 0 = false :: w at h
    simp only [List.length_nil,show records ([] : List (Table n)) = [] from rfl,List.reverse_nil,
      ones_zero,List.nil_append,Nat.mul_zero,Nat.zero_add,State.set_eq _ h,State.set_id]
    exact (Executes.loop_stop (by simp [Test.eval,h])).within
  | cons p ps ih =>
    rw [chunks,List.cons_append,List.cons_append,List.append_assoc,List.append_assoc] at h
    have he := RunsTo.loop_step (b := .top 0) (by simp [Test.eval,h])
      (gen_step p _ s h hd) (ih _ (by simp) hd)
    simp (disch := decide) only [set_order,State.set_set,State.set_here,State.set_other] at he
    rw [List.length_cons,ones_add,List.append_assoc (ones ps.length),records,
      List.flatMap_cons,List.reverse_append,List.append_assoc,Nat.mul_succ]
    refine he.mono ?_
    have : 0 < (n+1)^3 := by positivity
    omega

def scanGens := Program.seq (.seq (dropPrefix 10) genLoop) dropBit

def ready (s : State) := clean s ∧ s.reg 7 = [] ∧ s.reg 8 = []

theorem scanGens_run (ps : List (Table n)) (w : Bits) (s : State)
    (h : s.reg 0 = tagged 10 both ps ++ w) (hd : ready s) :
    RunsTo scanGens s (((s.set 0 w).set 7 (records ps).reverse).set 8 (ones ps.length))
      (281*(n+1)^3 * ps.length + 26) := by
  rw [tagged,List.append_assoc] at h
  have he := ((dropPrefix_run 10 _ s h).within.seq
    (gen_loop ps w _ (State.set_here ..) hd.1)).seq
    (dropBit_run false w _ (by simp)).within
  simp (disch := decide) only [set_order,State.set_set,State.set_other,hd.2.1,hd.2.2,
    List.append_nil] at he
  exact he.mono (by omega)

end GI.RAM.Window
