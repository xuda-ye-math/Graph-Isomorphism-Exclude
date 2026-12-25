module

public import GIMachine.First.Request.Fields
public import GIMachine.Encoding.Compare

@[expose] public section

/-!
# Retaining the original header

The unconsumed colour vector tells the machine how many bits to discard
from the reversed input copy. The original header remains in reverse
order for the final transfer onto the newly computed matrix.
-/

namespace GI.RAM.First.Request

open Window

theorem cancel_bits (v : Bits) (s : State) (h : s.reg 0 = v) :
    Executes (cancel 0 29) s ((s.set 0 []).set 29 ((s.reg 29).drop v.length))
      (4*v.length+1) := by
  induction v generalizing s with
  | nil =>
    rw [List.length_nil,List.drop_zero,s.set_eq h,State.set_id]
    exact .loop_stop (by simp [Test.eval,h])
  | cons a v ih =>
    have step := (Executes.op s (.pop 0)).seq (Executes.op _ (.pop 29))
    have hs := Executes.loop_step (b := .nonempty 0) (by simp [Test.eval,h]) step
      (ih _ (by simp [Op.apply,h]))
    simp (disch := decide) only [Op.apply,Op.cost,State.set_other,State.set_here,set_order,
      State.set_set,List.drop_tail] at hs
    rw [List.length_cons,show 4*(v.length+1)+1 = 1+(1+1+1)+(4*v.length+1) by omega]
    exact hs

def keep := Program.seq (transfer 28 29) (.seq (copy 0 28 5) (cancel 0 29))

theorem keep_run (H V : Bits) (s : State) (h : s.reg 0 = V)
    (h₅ : s.reg 5 = []) (h₂₈ : s.reg 28 = H ++ V) (h₂₉ : s.reg 29 = []) :
    RunsTo keep s (((s.set 0 []).set 28 V).set 29 H.reverse)
      (5*H.length+22*V.length+7) := by
  have hr := (transfer_exec s (show 28 ≠ 29 by decide) _ h₂₈).seq
    ((copy_exec _ (show 0 ≠ 28 by decide) (show 0 ≠ 5 by decide)
      (by decide) (by simp [h₅])).seq (cancel_bits V _ (by simp [h])))
  simp (disch := decide) only [State.set_other,State.set_here,set_order,State.set_set,
    h,h₂₉,List.append_nil,List.reverse_append,List.length_append] at hr
  rw [show (V.reverse ++ H.reverse).drop V.length = H.reverse by
      simpa only [List.length_reverse] using List.drop_left (l₁ := V.reverse) (l₂ := H.reverse)] at hr
  exact hr.within.mono (by omega)

end GI.RAM.First.Request
