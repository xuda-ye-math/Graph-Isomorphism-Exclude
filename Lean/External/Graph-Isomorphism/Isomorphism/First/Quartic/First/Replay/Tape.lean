module

public import GIMachine.Copy
public import GIMachine.Driver.Frames

@[expose] public section

/-!
# Transcript storage for the ordinary solver

A suspended call keeps the latest transcript ahead of the caller's
arbitrary saved word. The marker and unary length belong to the saved
record. Neither the old suffix nor the contents of memory are touched.
-/

namespace GI.Quartic.Large.Replay

open GI.RAM GI.RAM.Driver

def record (v tail : Bits) := true :: (frame v ++ tail)

theorem record_length (v tail : Bits) :
    (record v tail).length = 2*v.length+2+tail.length := by
  rw [record,List.length_cons,List.length_append,frame_length]
  omega

def archive (i : ℕ) := Program.seq (copy 0 1 2) (save 1 i 2)

def recover (i : ℕ) := Program.seq (.op (.pop i)) (restore 1 i 2)

def release (i : ℕ) := Program.seq (recover i) (clear 1)

variable {i : ℕ} (s : State) (hi : 2 < i) (h₁ : s.reg 1 = []) (h₂ : s.reg 2 = [])

include hi h₁ h₂

theorem archive_exec (v : Bits) (hv : s.reg 0 = v) :
    Executes (archive i) s (s.set i (record v (s.reg i))) (30*v.length+13) := by
  have h := copy_exec s (show 0 ≠ 1 by decide) (show 0 ≠ 2 by decide) (by decide) h₂
  rw [hv,h₁,List.append_nil] at h
  have e := save_exec (s.set 1 v) (show 1 ≠ i by omega) (show 1 ≠ 2 by decide)
    (by omega) v (State.set_here ..) (by simp [h₂])
  rw [State.set_set,State.set_eq _ h₁,State.set_other _ (show i ≠ 1 by omega)] at e
  rw [show 30*v.length+13 = 1+(13*v.length+3)+(17*v.length+9) by omega]
  exact h.seq e

theorem recover_exec (v tail : Bits) :
    Executes (recover i) (s.set i (record v tail)) ((s.set i tail).set 1 v)
      (16*v.length+9) := by
  have h := Executes.op (s.set i (record v tail)) (.pop i)
  rw [Op.apply,Op.cost,State.set_here,record,List.tail_cons,State.set_set] at h
  have e := restore_exec (s.set i (frame v ++ tail)) (show 1 ≠ i by omega)
    (show 1 ≠ 2 by decide) (by omega) v tail
    (by rw [State.set_other _ (by omega : 1 ≠ i),h₁])
    (by rw [State.set_other _ (by omega : 2 ≠ i),h₂]) (State.set_here ..)
  rw [State.swap_set _ (show 1 ≠ i by omega),State.set_set] at e
  rw [show 16*v.length+9 = 1+1+(16*v.length+7) by omega]
  exact h.seq e

theorem release_exec (v tail : Bits) :
    Executes (release i) (s.set i (record v tail)) (s.set i tail) (18*v.length+11) := by
  have h := clear_exec ((s.set i tail).set 1 v) 1 v (State.set_here ..)
  rw [State.set_set,State.set_eq _ (show (s.set i tail).reg 1 = [] by
    rw [State.set_other _ (by omega : 1 ≠ i),h₁])] at h
  rw [show 18*v.length+11 = 1+(16*v.length+9)+(2*v.length+1) by omega]
  exact (recover_exec s hi h₁ h₂ v tail).seq h

end GI.Quartic.Large.Replay
