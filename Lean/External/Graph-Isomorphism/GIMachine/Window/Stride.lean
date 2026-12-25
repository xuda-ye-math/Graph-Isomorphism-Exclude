module

public import GIMachine.Window.Square

@[expose] public section

/-!
# Expanding a point label into a diagonal address

Register seven contains the original degree in unary. One pass through
the loop writes one additional block of size n+1 to register four.
The initial and final labels use one-based indices.
-/

namespace GI.RAM.Window.Projection

def growStep := Program.seq (.op (.pop 3))
  (.seq (copy 7 4 5) (.op (.push 4 true)))

theorem grow_step (s : State) (n i : ℕ)
    (hd : s.reg 7 = ones n) (hi : s.reg 3 = ones (i+1)) (he : s.reg 5 = []) :
    Executes growStep s ((s.set 3 (ones i)).set 4 (ones (n+1) ++ s.reg 4))
      (13*n+7) := by
  have hr := (Executes.op s (.pop 3)).seq
    ((copy_exec _ (show 7 ≠ 4 by decide) (show 7 ≠ 5 by decide)
      (show 4 ≠ 5 by decide) (by simp [Op.apply,he])).seq (Executes.op _ (.push 4 true)))
  simp (disch := decide) only [Op.cost,Op.apply,State.set_here,State.set_other,
    State.set_set,hi,hd,ones_succ,List.tail_cons,ones_length] at hr
  rw [ones_succ,List.cons_append,show 13*n+7 = 1+1+(1+(13*n+3)+1) by omega]
  exact hr

def grow := Program.loop (.nonempty 3) growStep

theorem grow_run (s : State) (n i : ℕ)
    (hd : s.reg 7 = ones n) (hi : s.reg 3 = ones i) (he : s.reg 5 = []) :
    Executes grow s ((s.set 3 []).set 4 (ones ((n+1)*i) ++ s.reg 4))
      ((13*n+8)*i+1) := by
  induction i generalizing s with
  | zero =>
    rw [ones_zero] at hi
    rw [Nat.mul_zero,ones_zero,List.nil_append,State.set_eq _ hi,State.set_id,Nat.mul_zero]
    exact .loop_stop (by simp [Test.eval,hi])
  | succ i ih =>
    have hr := Executes.loop_step (b := .nonempty 3) (by simp [Test.eval,hi,ones_succ])
      (grow_step s n i hd hi he) (ih _ hd (by simp) he)
    simp (disch := decide) only [set_order,State.set_set,State.set_here] at hr
    rw [Nat.mul_succ,ones_add,List.append_assoc,Nat.mul_succ,
      show (13*n+8)*i+(13*n+8)+1 = 1+(13*n+7)+((13*n+8)*i+1) by omega]
    exact hr

def packIndex := Program.seq (.op (.pop 3))
  (.seq grow (.seq (transfer 4 3) (.op (.push 3 true))))

theorem pack_index (s : State) {n : ℕ} (i : Fin n)
    (hd : s.reg 7 = ones n) (hi : s.reg 3 = ones (i.val+1))
    (ha : s.reg 4 = []) (he : s.reg 5 = []) :
    RunsTo packIndex s (s.set 3 (ones ((corner i).val+1))) (20*(n+1)^2) := by
  have hg := grow_run (s.set 3 (ones i.val)) n i.val hd (State.set_here ..) he
  rw [State.set_other _ (show 4 ≠ 3 by decide),ha,List.append_nil] at hg
  have hp : Executes (.op (.pop 3)) s (s.set 3 (ones i.val)) 1 := by
    simpa [Op.apply,Op.cost,hi,ones_succ] using Executes.op s (.pop 3)
  have hr := hp.seq (hg.seq ((transfer_exec _ (show 4 ≠ 3 by decide) _
    (State.set_here ..)).seq (Executes.op _ (.push 3 true))))
  simp (disch := decide) only [Op.apply,Op.cost,State.set_here,State.set_other,
    State.set_set,set_order,ones_reverse,ones_length,List.append_nil] at hr
  rw [corner_val,ones_succ,← State.set_eq (s.set 3 _) (show (s.set 3
    (true :: ones ((n+1)*i.val))).reg 4 = [] from ha)]
  refine hr.within.mono ?_
  have h := Nat.mul_le_mul_left n i.isLt.le
  ring_nf at h ⊢
  omega

end GI.RAM.Window.Projection
