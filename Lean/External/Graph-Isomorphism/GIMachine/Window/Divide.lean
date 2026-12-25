module

public import GIMachine.Window.Stride

@[expose] public section

/-!
# Contracting a diagonal address

Each iteration removes one complete stride of n+1 bits and counts it
in register four. Validity of the square ensures exact divisibility.
-/

namespace GI.RAM.Window.Projection

def dropBlock := Program.loop (.nonempty 5) (.seq (.op (.pop 3)) (.op (.pop 5)))

theorem drop_block (s : State) (n : ℕ) (w : Bits)
    (hi : s.reg 3 = ones n ++ w) (he : s.reg 5 = ones n) :
    Executes dropBlock s ((s.set 3 w).set 5 []) (4*n+1) := by
  induction n generalizing s with
  | zero =>
    rw [ones_zero,List.nil_append] at hi
    rw [ones_zero] at he
    rw [State.set_eq _ hi,State.set_eq _ he]
    exact .loop_stop (by simp [Test.eval,he])
  | succ n ih =>
    rw [ones_succ,List.cons_append] at hi
    rw [ones_succ] at he
    have hr := Executes.loop_step (b := .nonempty 5) (by simp [Test.eval,he])
      ((Executes.op s (.pop 3)).seq (Executes.op _ (.pop 5)))
      (ih _ (by simp [Op.apply,hi]) (by simp [Op.apply,he]))
    simp (disch := decide) only [Op.cost,Op.apply,set_order,State.set_set] at hr
    rw [show 4*(n+1)+1 = 1+(1+1+1)+(4*n+1) by omega]
    exact hr

def shrinkStep := Program.seq (.op (.pop 3))
  (.seq (copy 7 5 6) (.seq dropBlock (.op (.push 4 true))))

theorem shrink_step (s : State) (n i : ℕ)
    (hd : s.reg 7 = ones n) (hi : s.reg 3 = ones ((n+1)*(i+1)))
    (he : s.reg 5 = []) (hf : s.reg 6 = []) :
    Executes shrinkStep s ((s.set 3 (ones ((n+1)*i))).set 4 (true :: s.reg 4))
      (17*n+9) := by
  rw [Nat.mul_succ,Nat.add_comm,ones_add,ones_succ,List.cons_append] at hi
  have hc := copy_exec (s.set 3 (ones n ++ ones ((n+1)*i))) (show 7 ≠ 5 by decide)
    (show 7 ≠ 6 by decide) (show 5 ≠ 6 by decide) hf
  simp only [State.set_other _ (show 7 ≠ 3 by decide),
    State.set_other _ (show 5 ≠ 3 by decide),hd,he,List.append_nil,ones_length] at hc
  have hp : Executes (.op (.pop 3)) s (s.set 3 (ones n ++ ones ((n+1)*i))) 1 := by
    simpa [Op.apply,Op.cost,hi] using Executes.op s (.pop 3)
  have hr := hp.seq (hc.seq ((drop_block _ n (ones ((n+1)*i)) (by simp)
    (State.set_here ..)).seq (Executes.op _ (.push 4 true))))
  simp (disch := decide) only [Op.apply,Op.cost,set_order,State.set_set,State.set_other] at hr
  rw [State.set_eq _ (show (s.set 3 (ones ((n+1)*i))).reg 5 = []
    from he)] at hr
  rw [show 17*n+9 = 1+1+(1+(13*n+3)+(1+(4*n+1)+1)) by omega]
  exact hr

def shrink := Program.loop (.nonempty 3) shrinkStep

theorem shrink_run (s : State) (n i : ℕ)
    (hd : s.reg 7 = ones n) (hi : s.reg 3 = ones ((n+1)*i))
    (he : s.reg 5 = []) (hf : s.reg 6 = []) :
    Executes shrink s ((s.set 3 []).set 4 (ones i ++ s.reg 4)) ((17*n+10)*i+1) := by
  induction i generalizing s with
  | zero =>
    rw [Nat.mul_zero,ones_zero] at hi
    rw [ones_zero,List.nil_append,State.set_eq _ hi,State.set_id,Nat.mul_zero]
    exact .loop_stop (by simp [Test.eval,hi])
  | succ i ih =>
    have hr := Executes.loop_step (b := .nonempty 3)
      (by rw [Test.eval,hi,Nat.mul_succ,← Nat.add_assoc,ones_succ]; rfl)
      (shrink_step s n i hd hi he hf) (ih _ hd (by simp) he hf)
    simp (disch := decide) only [set_order,State.set_set,State.set_here,ones_append_true] at hr
    rw [Nat.mul_succ,show (17*n+10)*i+(17*n+10)+1 = 1+(17*n+9)+((17*n+10)*i+1) by omega]
    exact hr

def unpackIndex := Program.seq (.op (.pop 3))
  (.seq shrink (.seq (transfer 4 3) (.op (.push 3 true))))

theorem unpack_index (s : State) {n : ℕ} (i : Fin n)
    (hd : s.reg 7 = ones n) (hi : s.reg 3 = ones ((corner i).val+1))
    (ha : s.reg 4 = []) (he : s.reg 5 = []) (hf : s.reg 6 = []) :
    RunsTo unpackIndex s (s.set 3 (ones (i.val+1))) (20*(n+1)^2) := by
  rw [corner_val,ones_succ] at hi
  have hs := shrink_run (s.set 3 (ones ((n+1)*i.val))) n i.val hd (State.set_here ..) he hf
  rw [State.set_other _ (show 4 ≠ 3 by decide),ha,List.append_nil] at hs
  have hp : Executes (.op (.pop 3)) s (s.set 3 (ones ((n+1)*i.val))) 1 := by
    simpa [Op.apply,Op.cost,hi] using Executes.op s (.pop 3)
  have hr := hp.seq (hs.seq ((transfer_exec _ (show 4 ≠ 3 by decide) _
    (State.set_here ..)).seq (Executes.op _ (.push 3 true))))
  simp (disch := decide) only [Op.apply,Op.cost,State.set_here,State.set_other,
    State.set_set,set_order,ones_reverse,ones_length,List.append_nil] at hr
  rw [ones_succ,← State.set_eq (s.set 3 _) (show (s.set 3 (true :: ones i.val)).reg 4 = [] from ha)]
  refine hr.within.mono ?_
  have h := Nat.mul_le_mul_left n i.isLt.le
  ring_nf at h ⊢
  omega

end GI.RAM.Window.Projection
