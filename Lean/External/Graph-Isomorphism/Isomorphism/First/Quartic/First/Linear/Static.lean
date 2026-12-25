module

public import Isomorphism.First.Quartic.First.Linear.Local

@[expose] public section

/-!
# Testing the internal payload before consulting the frame

The first computation receives exactly the internal payload. The copy
of the complete input survives until the success bit has been read.
On failure the computation receives the original word again.
-/

namespace GI.Quartic.Large.Linear

open GI.RAM GI.RAM.FrameTable.Promotion GI.Faithful GI.Faithful.Ordinary

def strip := Program.seq (.seq (.op (.push 0 true)) (Replay.release 0))
  (.seq (.op (.push 0 true)) (Replay.release 0))

def readPayload (k : ℕ) (p : Program) :=
  Program.seq (copy 0 (slot k) 2) (.seq strip p)

def accept (k : ℕ) :=
  Program.seq (clear (slot k)) (.seq (.op (.pop 0))
    (.seq (.op (.push 0 false)) (.op (.push 0 false))))

def test (k : ℕ) (p q : Program) :=
  Program.seq (readPayload k p) (.branch (.top 0) (accept k) (hardExit k q))

variable {s : State} {k : ℕ} (hs : Ports (6+k) s)
    {x y z b out : Bits} {p q : Program} {m n : ℕ}

include hs

theorem strip_run (x y z : Bits) :
    RunsTo strip (s.set 0 (wrap x y z)) (s.set 0 z) (9*(wrap x y z).length+9) := by
  have h₁ := hs.1 1 (by decide)
  have h₂ := hs.1 2 (by decide)
  have a := (push s 0 true (wrap x y z)).seq (drop_reply s h₁ h₂ x (Driver.frame y ++ z))
  have b := (push s 0 true (Driver.frame y ++ z)).seq (drop_reply s h₁ h₂ y z)
  apply (a.seq b).mono
  rw [wrap_length]
  omega

theorem readPayload_run
    (h : RunsTo p ((s.set (slot k) (wrap x y z)).set 0 z)
      ((s.set (slot k) (wrap x y z)).set 0 b) m) :
    RunsTo (readPayload k p) (s.set 0 (wrap x y z))
      ((s.set (slot k) (wrap x y z)).set 0 b) (22*(wrap x y z).length+14+m) := by
  have e := copy_exec (s.set 0 (wrap x y z)) (show 0 ≠ slot k by unfold slot; omega)
    (show 0 ≠ 2 by decide) (by unfold slot; omega) (by simp [hs.1 2 (by decide)])
  rw [State.set_here,State.set_other _ (by unfold slot; omega : slot k ≠ 0),
    hs.2 (slot k) le_rfl,List.append_nil,State.swap_set _ (by unfold slot; omega : 0 ≠ slot k)] at e
  exact (e.within.seq ((strip_run (saved hs _) x y z).seq h)).mono (by omega)

theorem accept_run
    (h : RunsTo p ((s.set (slot k) (wrap x y z)).set 0 z)
      ((s.set (slot k) (wrap x y z)).set 0 (true :: out)) m) :
    RunsTo (test k p q) (s.set 0 (wrap x y z)) (s.set 0 (false :: false :: out))
      (24*(wrap x y z).length+24+m) := by
  have e := erase (s.set 0 (true :: out)) (slot k)
    (by rw [State.set_other _ (by unfold slot; omega : slot k ≠ 0)]; exact hs.2 _ le_rfl)
    (wrap x y z)
  rw [State.swap_set _ (by unfold slot; omega : 0 ≠ slot k)] at e
  have a := e.seq ((pop s 0 true out).seq ((push s 0 false out).seq (push s 0 false (false :: out))))
  apply ((readPayload_run hs h).seq (RunsTo.choose_yes (by simp [Test.eval]) a)).mono
  omega

theorem retry_run
    (h : RunsTo p ((s.set (slot k) (wrap x y z)).set 0 z)
      ((s.set (slot k) (wrap x y z)).set 0 [false]) m)
    (hq : RunsTo q (s.set 0 (wrap x y z)) (s.set 0 out) n) :
    RunsTo (test k p q) (s.set 0 (wrap x y z)) (s.set 0 out)
      (32*(wrap x y z).length+24+m+n) := by
  have e := pop (s.set (slot k) (wrap x y z)) 0 false []
  rw [State.set_eq _ ((saved hs (wrap x y z)).1 0 (by decide))] at e
  have t := move_empty s (show slot k ≠ 0 by unfold slot; omega)
    (by unfold slot; omega) (by decide) (wrap x y z) (hs.2 _ le_rfl)
    (hs.1 0 (by decide)) (hs.1 19 (by decide))
  apply ((readPayload_run hs h).seq (RunsTo.choose_no (by simp [Test.eval])
    (e.seq (t.seq hq)))).mono
  omega

end GI.Quartic.Large.Linear
