module

public import GIMachine.WindowInput.Pair.Layout

@[expose] public section

/-!
# Multiplication by the retained degree

The repeated-copy loop implements unary multiplication. It supplies both
the header of a square permutation and the address of each output entry.
-/

namespace GI.RAM.WindowInput.Pair

open Window

def repeatBlock := Program.loop (.nonempty 3) (.seq (.op (.pop 3)) (copy 25 4 5))

theorem repeatBlock_run (n x : ℕ) (s : State) (hd : s.reg 25 = ones n)
    (hx : s.reg 3 = ones x) (h₅ : s.reg 5 = []) :
    Executes repeatBlock s ((s.set 3 []).set 4 (ones (n*x) ++ s.reg 4)) ((13*n+6)*x+1) := by
  induction x generalizing s with
  | zero =>
    rw [ones_zero] at hx
    rw [Nat.mul_zero,ones_zero,List.nil_append,State.set_eq _ hx,State.set_id,Nat.mul_zero]
    exact .loop_stop (by simp [Test.eval,hx])
  | succ x ih =>
    have hc := (Executes.op s (.pop 3)).seq (copy_exec _ (show 25 ≠ 4 by decide)
      (show 25 ≠ 5 by decide) (by decide) (by simp [Op.apply,h₅]))
    simp (disch := decide) only [Op.apply,Op.cost,State.set_other,hd,ones_length,hx,ones_succ,
      List.tail_cons] at hc
    have he := Executes.loop_step (b := .nonempty 3) (by simp [Test.eval,hx,ones_succ])
      hc (ih _ hd (by simp) h₅)
    simp (disch := decide) only [set_order,State.set_set,State.set_here] at he
    rw [Nat.mul_succ,ones_add,List.append_assoc,Nat.mul_succ,
      show (13*n+6)*x+(13*n+6)+1 = 1+(1+1+(13*n+3))+((13*n+6)*x+1) by omega]
    exact he

def joinPoint := Program.seq (.op (.pop 3)) (.seq repeatBlock (transfer 4 3))

theorem joinPoint_run {n : ℕ} (i j : Fin n) (s : State) (hd : s.reg 25 = ones n)
    (h₃ : s.reg 3 = ones (i.val+1)) (h₄ : s.reg 4 = ones (j.val+1)) (h₅ : s.reg 5 = []) :
    RunsTo joinPoint s ((s.set 3 (ones (j.val+n*i.val+1))).set 4 []) (25*(n+1)^2) := by
  have hp : Executes (.op (.pop 3)) s (s.set 3 (ones i.val)) 1 := by
    simpa [Op.apply,Op.cost,h₃,ones_succ] using Executes.op s (.pop 3)
  have hr := repeatBlock_run n i.val (s.set 3 (ones i.val)) hd (State.set_here ..) h₅
  rw [State.set_other _ (show 4 ≠ 3 by decide),h₄,← ones_add,
    show n*i.val+(j.val+1) = j.val+n*i.val+1 by omega] at hr
  have he := hp.seq (hr.seq (transfer_exec _ (show 4 ≠ 3 by decide) _ (State.set_here ..)))
  simp (disch := decide) only [set_order,State.set_here,State.set_other,State.set_set,
    ones_reverse,ones_length,List.append_nil] at he
  refine he.within.mono ?_
  have hi := Nat.mul_le_mul_left n i.isLt.le
  ring_nf at hi ⊢
  omega

def squareSize := Program.seq (copy 25 3 5) (.seq repeatBlock (prependUnary 4 1))

theorem squareSize_run (n : ℕ) (s : State) (hd : s.reg 25 = ones n) (h₃ : s.reg 3 = [])
    (h₄ : s.reg 4 = []) (h₅ : s.reg 5 = []) :
    RunsTo squareSize s (s.set 1 (Codec.nat.put (n*n) ++ s.reg 1)) (40*(n+1)^2) := by
  have hc := copy_exec s (show 25 ≠ 3 by decide) (show 25 ≠ 5 by decide) (by decide) h₅
  rw [hd,h₃,ones_length,List.append_nil] at hc
  have hr := repeatBlock_run n n (s.set 3 (ones n)) hd (State.set_here ..) h₅
  rw [State.set_other _ (show 4 ≠ 3 by decide),h₄,List.append_nil] at hr
  have he := hc.seq (hr.seq (prependUnary_exec _ (show 4 ≠ 1 by decide) _ (State.set_here ..)))
  simp (disch := decide) only [State.set_other,State.set_set,State.set_eq _ h₃,
    State.set_eq _ h₄] at he
  exact he.within.mono (by nlinarith)

end GI.RAM.WindowInput.Pair
