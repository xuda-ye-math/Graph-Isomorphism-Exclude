module

public import GIMachine.Quartic.Ordinary.Tape.Move
public import Isomorphism.First.Quartic.First.Replay.Tape
public import Isomorphism.First.Quartic.Ordinary.Residual.Trace

@[expose] public section

/-!
# Replaying an ordinary transcript in chronological order

Register 0 starts with the newest reply above the earlier replies and
a false delimiter above the initial input. Moving each reply to the
front of register 32+k puts the oldest reply first. The loop invariant
allows an arbitrary tape suffix, including previously moved replies.
-/

namespace GI.Quartic.OrdinaryRAM

open GI.RAM GI.RAM.FrameTable.Promotion GI.Quartic.Large

private def recorded (x : Bits) (l : List (Bits × Bits)) :=
  l.foldl (fun v z => Replay.record z.2 v) (false :: x)

private theorem recorded_snoc (x : Bits) (l : List (Bits × Bits)) (z : Bits × Bits) :
    recorded x (l ++ [z]) = Replay.record z.2 (recorded x l) := by
  rw [recorded, List.foldl_append]
  rfl

private theorem tape_snoc (l : List (Bits × Bits)) (z : Bits × Bits) :
    tape (l ++ [z]) = tape l ++ Driver.frame z.2 := by
  simp only [tape, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem transcript_length (x : Bits) (l : List (Bits × Bits)) :
    (l.foldl (fun v z => Replay.record z.2 v) (false :: x)).length =
      x.length + (tape l).length + l.length + 1 := by
  change (recorded x l).length = _
  induction l using List.reverseRecOn with
  | nil => simp [recorded, tape]
  | append_singleton l z ih =>
    rw [recorded_snoc, Replay.record_length, ih, tape_snoc, List.length_append,
      Driver.frame_length, List.length_append, List.length_singleton]
    omega

theorem tape_length (x : Bits) (l : List (Bits × Bits)) :
    x.length + (tape l).length ≤
      (l.foldl (fun v z => Replay.record z.2 v) (false :: x)).length := by
  rw [transcript_length]
  omega

def reverseTape (k : ℕ) : Program :=
  .seq (.loop (.top 0) (QuarticTape.move (32+k))) (.op (.pop 0))

private theorem scan_run (k : ℕ) (s : State) (hs : Ports (6+k) s)
    (x : Bits) (l : List (Bits × Bits)) (tail : Bits) :
    RunsTo (.loop (.top 0) (QuarticTape.move (32+k)))
      ((s.set (32+k) tail).set 0 (recorded x l))
      ((s.set (32+k) (tape l ++ tail)).set 0 (false :: x))
      (17 * ((tape l).length + l.length) + 1) := by
  induction l using List.reverseRecOn generalizing tail with
  | nil => exact (Executes.loop_stop rfl).within
  | append_singleton l z ih =>
    have step := QuarticTape.move_exec (show 2 < 32+k by omega) (s.set (32+k) tail)
      (by rw [State.set_other _ (by omega)]; exact hs.1 1 (by decide))
      (by rw [State.set_other _ (by omega)]; exact hs.1 2 (by decide))
      z.2 (recorded x l)
    rw [State.set_here, State.set_set] at step
    rw [recorded_snoc, tape_snoc, List.append_assoc]
    apply (RunsTo.loop_step (b := .top 0) rfl step.within
      (ih (Driver.frame z.2 ++ tail))).mono
    rw [List.length_append, Driver.frame_length, List.length_append, List.length_singleton]
    omega

theorem reverseTape_linear (k : ℕ) (s : State) (hs : Ports (6+k) s)
    (x : Bits) (l : List (Bits × Bits)) :
    let v := l.foldl (fun v z => Replay.record z.2 v) (false :: x)
    RunsTo (reverseTape k) (s.set 0 v) ((s.set (32+k) (tape l)).set 0 x)
      (17 * v.length) := by
  have scan := scan_run k s hs x l []
  rw [State.set_eq _ (hs.2 (32+k) (by omega)), List.append_nil] at scan
  apply (scan.seq (QuarticTape.pop_exec _ 0 false x).within).mono
  rw [transcript_length]
  omega

theorem reverseTape_run (k : ℕ) (s : State) (hs : Ports (6+k) s)
    (x : Bits) (l : List (Bits × Bits)) :
    let v := l.foldl (fun v z => Replay.record z.2 v) (false :: x)
    RunsTo (reverseTape k) (s.set 0 v) ((s.set (32+k) (tape l)).set 0 x)
      (17 * (v.length + 1)^1) := by
  apply (reverseTape_linear k s hs x l).mono
  rw [pow_one]
  omega

end GI.Quartic.OrdinaryRAM
