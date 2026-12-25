module

public import GIMachine.WindowInput.Pair.Table
public import GIMachine.Window.Generators

@[expose] public section

/-!
# Accumulating product generators

Each table contributes its active coordinate, and a counter in register
eighteen tracks the exact total across the two input lists. Register
sixteen stores reversed records in preparation for the final transfer.
-/

namespace GI.RAM.WindowInput.Pair

open Window

variable {n : ℕ} (left : Bool)

def stage := Program.seq (expand left) (transfer 1 16)

theorem stage_run (p : Table n) (s : State) (w : Bits)
    (h : s.reg 0 = (Codec.permutation n).put p ++ w) (hd : s.reg 25 = ones n)
    (he : emptyTable s) (h₁ : s.reg 1 = []) :
    RunsTo (stage left) s ((s.set 0 w).set 16
      (((Codec.permutation (n*n)).put (active left p)).reverse ++ s.reg 16)) (280*(n+1)^4) := by
  have hx := expand_run left p s w h hd he
  rw [h₁,List.append_nil] at hx
  have hr := hx.seq (transfer_exec _ (show 1 ≠ 16 by decide) _ (State.set_here ..)).within
  simp (disch := decide) only [State.set_set,State.set_other] at hr
  rw [State.set_eq _ (show (s.set 0 w).reg 1 = [] from h₁)] at hr
  refine hr.mono ?_
  have hb := table_length (active left p)
  ring_nf at hb ⊢
  omega

def listStep := Program.seq (stage left) (.seq (.op (.pop 15)) (.op (.push 18 true)))

def listLoop := Program.loop (.nonempty 15) (listStep left)

theorem listLoop_run (ps : List (Table n)) (s : State) (w : Bits)
    (h : s.reg 0 = records ps ++ w) (hd : s.reg 25 = ones n) (he : emptyTable s)
    (h₁ : s.reg 1 = []) (hc : s.reg 15 = ones ps.length) :
    RunsTo (listLoop left) s ((((s.set 0 w).set 15 []).set 16
      ((records (ps.map (active left))).reverse ++ s.reg 16)).set 18
      (ones ps.length ++ s.reg 18)) (285*(n+1)^4*ps.length+1) := by
  induction ps generalizing s with
  | nil =>
    change s.reg 0 = w at h
    change s.reg 15 = [] at hc
    simp only [List.map_nil,show records ([] : List (Table (n*n))) = [] from rfl,
      List.reverse_nil,List.length_nil,ones_zero,List.nil_append,State.set_eq _ h,
      State.set_eq _ hc,State.set_id,Nat.mul_zero,Nat.zero_add]
    exact (Executes.loop_stop (by simp [Test.eval,hc])).within
  | cons p ps ih =>
    change s.reg 0 = ((Codec.permutation n).put p ++ records ps) ++ w at h
    rw [List.append_assoc] at h
    rw [List.length_cons,ones_succ] at hc
    have hs := (stage_run left p s _ h hd he h₁).seq
      ((Executes.op _ (.pop 15)).seq (Executes.op _ (.push 18 true))).within
    simp (disch := decide) only [Op.apply,Op.cost,State.set_other,hc,List.tail_cons] at hs
    have hr := RunsTo.loop_step (b := .nonempty 15) (by simp [Test.eval,hc]) hs
      (ih _ (by simp) (by simp [hd]) he (by simp [h₁]) (by simp))
    simp (disch := decide) only [set_order,State.set_here,State.set_other,
      State.set_set,ones_append_true] at hr
    rw [List.length_cons,List.map_cons,records,List.flatMap_cons,List.reverse_append,
      List.append_assoc,Nat.mul_succ]
    exact hr.mono (by have : 0 < (n+1)^4 := by positivity
                      omega)

def readList := Program.seq (readUnary 0 15) (listLoop left)

theorem readList_run (ps : List (Table n)) (s : State) (w : Bits)
    (h : s.reg 0 = (Codec.permutation n).list.put ps ++ w) (hd : s.reg 25 = ones n)
    (he : emptyTable s) (h₁ : s.reg 1 = []) (h₁₅ : s.reg 15 = []) :
    RunsTo (readList left) s (((s.set 0 w).set 16
      ((records (ps.map (active left))).reverse ++ s.reg 16)).set 18
      (ones ps.length ++ s.reg 18)) (290*(n+1)^4*ps.length+5) := by
  change s.reg 0 = (Codec.nat.put ps.length ++ records ps) ++ w at h
  rw [List.append_assoc] at h
  have hc := readUnary_exec s (show 0 ≠ 15 by decide) _ _ h
  rw [h₁₅,List.append_nil] at hc
  have hr := hc.within.seq
    (listLoop_run left ps _ w (by simp) (by simp [hd]) he (by simp [h₁]) (by simp))
  simp (disch := decide) only [set_order,State.set_set,State.set_other] at hr
  rw [State.set_eq _ (show (s.set 0 w).reg 15 = [] from h₁₅)] at hr
  refine hr.mono ?_
  ring_nf
  omega

end GI.RAM.WindowInput.Pair
