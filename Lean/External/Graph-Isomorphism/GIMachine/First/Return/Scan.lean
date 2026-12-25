module

public import GIMachine.First.Request.Columns
public import GIMachine.Window.List

@[expose] public section

/-!
# Recovering both projections of a serialized column list

The two forward arrays of a column are written consecutively to the
reversed data stack. The inverse arrays are consumed. Register eight
is incremented only after a full pair, preserving the list count.
-/

namespace GI.RAM.First.Return

open Window

variable {p x : ℕ}

def readPair := Program.seq forward forward

theorem pair_run (g : Window.Table p × Window.Table x) (w : Bits) (s : State)
    (h : s.reg 0 = Request.pairWire g ++ w) (hd : clean s) :
    RunsTo readPair s
      ((s.set 0 w).set 7 ((Request.pairBits g).reverse ++ s.reg 7))
      (505*(p+x+1)^3) := by
  rw [Request.pairWire,List.append_assoc] at h
  have hr := (forward_run g.1 s _ h hd).seq (forward_run g.2 _ w (by simp) hd)
  simp (disch := decide) only [State.set_here,set_order,State.set_set] at hr
  rw [Request.pairBits,List.reverse_append,List.append_assoc]
  refine hr.mono ?_
  ring_nf
  omega

def step := Program.seq dropTwo (.seq readPair
  (.seq (.op (.push 8 true)) (dropPrefix 10)))

theorem step_run (g : Window.Table p × Window.Table x) (w : Bits) (s : State)
    (h : s.reg 0 = true :: false :: (Request.pairWire g ++ (ones 10 ++ w))) (hd : clean s) :
    RunsTo step s (((s.set 0 w).set 7
      ((Request.pairBits g).reverse ++ s.reg 7)).set 8 (true::s.reg 8))
      (535*(p+x+1)^3) := by
  have hr := (dropTwo_run _ _ _ s h).within.seq
    ((pair_run g _ _ (State.set_here ..) hd).seq
      ((Executes.op _ (.push 8 true)).within.seq
        (dropPrefix_run 10 w _ (by simp [Op.apply])).within))
  simp (disch := decide) only [Op.cost,Op.apply,set_order,State.set_set,State.set_other] at hr
  refine hr.mono ?_
  have : 0 < (p+x+1)^3 := by positivity
  omega

def loop := Program.loop (.top 0) step

theorem loop_run (ys : List (Window.Table p × Window.Table x)) (w : Bits) (s : State)
    (h : s.reg 0 = chunks 10 Request.pairWire ys ++ w) (hd : clean s) :
    RunsTo loop s (((s.set 0 (false::w)).set 7
      ((Request.pairs ys).reverse ++ s.reg 7)).set 8 (ones ys.length ++ s.reg 8))
      (536*(p+x+1)^3 * ys.length + 1) := by
  induction ys generalizing s with
  | nil =>
    change s.reg 0 = false :: w at h
    simp only [List.length_nil,Request.pairs,List.flatMap_nil,List.reverse_nil,
      ones_zero,List.nil_append,Nat.mul_zero,Nat.zero_add,State.set_eq _ h,State.set_id]
    exact (Executes.loop_stop (by simp [Test.eval,h])).within
  | cons g ys ih =>
    rw [chunks,List.cons_append,List.cons_append,List.append_assoc,List.append_assoc] at h
    have hr := RunsTo.loop_step (b := .top 0) (by simp [Test.eval,h])
      (step_run g _ s h hd) (ih _ (by simp) hd)
    simp (disch := decide) only [set_order,State.set_set,State.set_here,State.set_other] at hr
    rw [List.length_cons,ones_add,List.append_assoc (ones ys.length),Request.pairs,
      List.flatMap_cons,List.reverse_append,List.append_assoc,Nat.mul_succ]
    refine hr.mono ?_
    have : 0 < (p+x+1)^3 := by positivity
    omega

def scan := Program.seq (.seq (dropPrefix 10) loop) dropBit

theorem scan_run (ys : List (Window.Table p × Window.Table x)) (w : Bits) (s : State)
    (h : s.reg 0 = Request.packed ys ++ w) (hd : ready s) :
    RunsTo scan s (((s.set 0 w).set 7 (Request.pairs ys).reverse).set 8 (ones ys.length))
      (536*(p+x+1)^3 * ys.length + 26) := by
  rw [Request.packed,tagged,List.append_assoc] at h
  have hr := ((dropPrefix_run 10 _ s h).within.seq
    (loop_run ys w _ (State.set_here ..) hd.1)).seq
    (dropBit_run false w _ (by simp)).within
  simp (disch := decide) only [set_order,State.set_set,State.set_other,hd.2.1,hd.2.2,
    List.append_nil] at hr
  exact hr.mono (by omega)

end GI.RAM.First.Return
