module

public import GIMachine.Driver.Run
public import Isomorphism.LogSquared.Feedback.Compile

@[expose] public section

/-! # Move exactly one continuation across two word registers -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

def shift (i j h t : ℕ) : Program :=
  .seq (restore h i t) (save h j t)

theorem shift_run (s : State) {i j h t : ℕ} (ij : i ≠ j) (hi : h ≠ i)
    (hj : h ≠ j) (ht : h ≠ t) (it : i ≠ t) (jt : j ≠ t)
    (e : s.reg h = []) (a : s.reg t = []) (u v w : Bits) :
    Executes (shift i j h t) ((s.set i (Driver.frame w ++ u)).set j v)
      ((s.set i u).set j (true :: (Driver.frame w ++ v))) (33*w.length+17) := by
  have r := restore_exec ((s.set i (Driver.frame w ++ u)).set j v) hi ht it w u
    (by simp [hi,hj,e]) (by simp [it.symm,jt.symm,a]) (by simp [ij])
  rw [State.swap_set _ hi,State.swap_set _ ij.symm,State.set_set] at r
  have p := save_exec (((s.set i u).set j v).set h w) hj ht jt w
    (State.set_here ..) (by simp [it.symm,jt.symm,ht.symm,a])
  rw [State.set_other _ hj.symm,State.set_here,State.set_set,
    State.set_eq _ (show ((s.set i u).set j v).reg h = [] from by simp [hi,hj,e]),
    State.set_set] at p
  unfold shift
  convert r.seq p using 1
  omega

end GI.LogSquared.Replay
end
