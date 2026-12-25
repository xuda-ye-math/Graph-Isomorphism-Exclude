module

public import Isomorphism.First.Quartic.First.Linear.Peel

@[expose] public section

/-!
# Dispatching the linear prefix on the bit machine

One private register keeps the unmodified transcript while the probe
examines the initial frame. A hard exit receives that transcript back.
A single answer is unframed into register one. A negative answer needs
only two false output bits, so it bypasses the positive descent.
-/

namespace GI.Quartic.Large.Linear

open GI.RAM GI.RAM.Driver GI.RAM.FrameTable.Promotion Replay

def slot (k : ℕ) := 26+(6+k)

def probe (k : ℕ) (p : Program) :=
  Program.seq (copy 0 (slot k) 2) (.seq peel p)

def hardExit (k : ℕ) (q : Program) :=
  Program.seq (.op (.pop 0)) (.seq (move (slot k) 0) q)

def initialExit (k : ℕ) := Program.seq (clear (slot k)) (.op (.pop 0))

def unwrap (k : ℕ) :=
  Program.seq (clear 0) (.seq (recover (slot k))
    (.seq (.op (.pop (slot k))) (move (slot k) 0)))

def negative := Program.seq (.op (.pop 1)) (.seq (clear 0) (.op (.push 0 false)))

def finish (k : ℕ) (p : Program) :=
  Program.seq (unwrap k) (.seq (.branch (.top 1) p negative) (.op (.push 0 false)))

def dispatch (k : ℕ) (p a q : Program) :=
  Program.seq (probe k p) (.branch (.top 0) (hardExit k q)
    (.branch (.top (slot k)) (finish k a) (initialExit k)))

variable {k : ℕ} {s : State} (hs : Ports (6+k) s)
    {x v w r out : Bits} {a p q : Program} {m n : ℕ}

include hs

theorem saved (v : Bits) : Ports (6+(k+1)) (s.set (slot k) v) := by
  constructor
  · intro i hi
    rw [State.set_other _ (by unfold slot; omega : i ≠ slot k)]
    exact hs.1 i hi
  · intro i hi
    rw [State.set_other _ (by unfold slot; omega : i ≠ slot k)]
    exact hs.2 i (by omega)

theorem probe_run (hv : History x v)
    (h : RunsTo p ((s.set (slot k) v).set 0 x) ((s.set (slot k) v).set 0 w) m) :
    RunsTo (probe k p) (s.set 0 v) ((s.set (slot k) v).set 0 w) (22*v.length+8+m) := by
  have e := copy_exec (s.set 0 v) (show 0 ≠ slot k by unfold slot; omega)
    (show 0 ≠ 2 by decide) (by unfold slot; omega) (by simp [hs.1 2 (by decide)])
  rw [State.set_here,State.set_other _ (by unfold slot; omega : slot k ≠ 0),
    hs.2 (slot k) le_rfl,List.append_nil,State.swap_set _ (by unfold slot; omega : 0 ≠ slot k)] at e
  have hu := (saved hs v).1
  exact (e.within.seq ((peel_run _ (hu 1 (by decide)) (hu 2 (by decide)) hv).seq h)).mono
    (by omega)

theorem hard_run (hv : History x v)
    (h : RunsTo p ((s.set (slot k) v).set 0 x) ((s.set (slot k) v).set 0 [true]) m)
    (hq : RunsTo q (s.set 0 v) (s.set 0 out) n) :
    RunsTo (dispatch k p a q) (s.set 0 v) (s.set 0 out) (32*v.length+16+m+n) := by
  have e := pop (s.set (slot k) v) 0 true []
  rw [State.set_eq _ ((saved hs v).1 0 (by decide))] at e
  have t := move_empty s (show slot k ≠ 0 by unfold slot; omega)
    (by unfold slot; omega) (by decide) v (hs.2 _ le_rfl)
    (hs.1 0 (by decide)) (hs.1 19 (by decide))
  apply ((probe_run hs hv h).seq (RunsTo.choose_yes (by simp [Test.eval])
    (e.seq (t.seq hq)))).mono
  omega

theorem initial_run
    (h : RunsTo p ((s.set (slot k) (false :: x)).set 0 x)
      ((s.set (slot k) (false :: x)).set 0 (false :: out)) m) :
    RunsTo (dispatch k p a q) (s.set 0 (false :: x)) (s.set 0 out)
      (24*(false :: x).length+16+m) := by
  have e := erase (s.set 0 (false :: out)) (slot k)
    (by rw [State.set_other _ (by unfold slot; omega : slot k ≠ 0)]; exact hs.2 _ le_rfl)
    (false :: x)
  rw [State.swap_set _ (by unfold slot; omega : 0 ≠ slot k)] at e
  apply ((probe_run hs .initial h).seq (RunsTo.choose_no (by simp [Test.eval])
    (RunsTo.choose_no (by simp [Test.eval,slot]) (e.seq (pop s 0 false out))))).mono
  omega

theorem unwrap_run (x r w : Bits) :
    RunsTo (unwrap k) ((s.set (slot k) (record r (false :: x))).set 0 w)
      ((s.set 0 x).set 1 r) (2*w.length+16*r.length+10*x.length+17) := by
  have hi : 19 < slot k := by unfold slot; omega
  have e := erase _ 0 ((saved hs (record r (false :: x))).1 0 (by decide)) w
  have u := recover_exec s (show 2 < slot k by omega) (hs.1 1 (by decide)) (hs.1 2 (by decide))
    r (false :: x)
  rw [State.swap_set _ (show slot k ≠ 1 by omega)] at u
  have t := move_empty (s.set 1 r) (show slot k ≠ 0 by omega)
    (by omega) (by decide) x
    (by rw [State.set_other _ (by omega : slot k ≠ 1)]; exact hs.2 _ le_rfl)
    (by simp [hs.1 0 (by decide)]) (by simp [hs.1 19 (by decide)])
  rw [State.swap_set _ (by decide : 1 ≠ 0)] at t
  exact (e.seq (u.within.seq ((pop (s.set 1 r) (slot k) false x).seq t))).mono (by omega)

theorem negative_run (x : Bits) :
    RunsTo negative ((s.set 0 x).set 1 [false]) (s.set 0 [false]) (2*x.length+5) := by
  have e := pop (s.set 0 x) 1 false []
  rw [State.set_eq _ (show (s.set 0 x).reg 1 = [] by simp [hs.1 1 (by decide)])] at e
  have h := push s 0 false []
  rw [State.set_eq _ (hs.1 0 (by decide))] at h
  exact (e.seq ((erase s 0 (hs.1 0 (by decide)) x).seq h)).mono (by omega)

theorem answer_run
    (h : RunsTo p ((s.set (slot k) (record r (false :: x))).set 0 x)
      ((s.set (slot k) (record r (false :: x))).set 0 (false :: w)) m)
    (ha : RunsTo (.branch (.top 1) a negative) ((s.set 0 x).set 1 r)
      (s.set 0 out) n) :
    RunsTo (dispatch k p a q) (s.set 0 (record r (false :: x))) (s.set 0 (false :: out))
      (44*(record r (false :: x)).length+36+3*m+n) := by
  have ht := Driver.register_length h 0
  rw [State.set_here,State.set_here,List.length_cons] at ht
  have t := (unwrap_run hs x r (false :: w)).seq (ha.seq (push s 0 false out))
  apply ((probe_run hs (.reply _ .initial) h).seq (RunsTo.choose_no (by simp [Test.eval])
    (RunsTo.choose_yes (by simp [Test.eval,slot,Replay.record]) t))).mono
  rw [record_length,List.length_cons,List.length_cons]
  omega

end GI.Quartic.Large.Linear
