module

public import Isomorphism.First.Quartic.First.Replay.Advance
public import Isomorphism.First.Quartic.First.Short
public import Isomorphism.First.Alternative.Short.Source.Channel

@[expose] public section

/-!
# Replay operations on the ordinary channel

All transitions hold simultaneously for arbitrary caller states, parent
degrees and saved suffixes. The fixed input degree in register 26 is
available to the local computation at every turn.
-/

namespace GI.Quartic.Large.Replay

open GI.RAM
open GI.Graph.FirstPlans.Alternative.Candidate (buffer)
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Batch Context live parent)
open GI.Graph.FirstPlans.Alternative.Promoted (held held_write held_ports live_zero live_ports)

variable {k d : ℕ} (n : ℕ) (v w : Bits)

theorem degree (a : Context k d) :
    (held n [] w a).reg 26 = Codec.nat.put d := by
  rw [held,State.set_other _ (show 26 ≠ (buffer k).saved by change 26 ≠ 29+k; omega),
    live,State.set_other _ (show 26 ≠ parent k by unfold parent; omega)]
  change ((a.base.set 0 []).set 28 a.tail).reg 26 = _
  rw [State.set_other _ (by decide : 26 ≠ 28),State.set_other _ (by decide : 26 ≠ 0)]
  exact a.ready.2

theorem push_run (b : Bool) :
    Batch (.op (.push 0 b)) (held (k := k) (d := d) n v w) (held n (b :: v) w) 1 := by
  intro a
  have h := Executes.op ((held n [] w a).set 0 v) (.push 0 b)
  rw [Op.apply,Op.cost,State.set_here,State.set_set,held_write,held_write] at h
  exact h.within

theorem pop_run (b : Bool) :
    Batch (.op (.pop 0)) (held (k := k) (d := d) n (b :: v) w) (held n v w) 1 := by
  intro a
  have h := Executes.op ((held n [] w a).set 0 (b :: v)) (.pop 0)
  rw [Op.apply,Op.cost,State.set_here,List.tail_cons,State.set_set,held_write,held_write] at h
  exact h.within

theorem top (b : Bool) (a : Context k d) : (Test.top 0).eval (held n (b :: v) w a) = b := by
  rw [← held_write]
  simp [Test.eval]

theorem archive_run :
    Batch (archive (buffer k).saved) (held (k := k) (d := d) n v w)
      (held n v (record v w)) (30*v.length+13) := by
  intro a
  have e (i : ℕ) (h : 1 ≤ i) (h' : i ≤ 2) : (held n v w a).reg i = [] := by
    rw [← held_write,State.set_other _ (by omega : i ≠ 0)]
    exact (held_ports a n w).1 _ (by omega)
  have h := archive_exec (held n v w a)
    (show 2 < (buffer k).saved by change 2 < 29+k; omega)
    (e 1 le_rfl (by decide)) (e 2 (by decide) le_rfl) v
    (by rw [← held_write,State.set_here])
  rw [held,State.set_here,State.set_set] at h
  exact h.within

theorem release_run (u : Bits) :
    Batch (release (buffer k).saved) (held (k := k) (d := d) n u (record v w))
      (held n u w) (18*v.length+11) := by
  intro a
  have e (i : ℕ) (h : 1 ≤ i) (h' : i ≤ 2) : (live n u a).reg i = [] := by
    rw [← GI.Graph.FirstPlans.Alternative.Promoted.live_write,State.set_other _ (by omega : i ≠ 0)]
    exact (live_ports a n).1 _ (by omega)
  exact (release_exec (live n u a)
    (show 2 < (buffer k).saved by change 2 < 29+k; omega)
    (e 1 le_rfl (by decide)) (e 2 (by decide) le_rfl) v w).within

theorem advance_run (r : Bits) :
    Batch (advance (buffer k).saved) (held (k := k) (d := d) n r (record v w))
      (held n (record r v) w) (26*v.length+37*r.length+43) := by
  intro a
  have hs := (live_ports a n).1
  have h := advance_exec (live n [] a)
    (show 19 < (buffer k).saved by change 19 < 29+k; omega)
    (hs _ (by decide)) (hs _ (by decide)) (hs _ (by decide)) (hs _ (by decide)) r v w
  rw [GI.Graph.FirstPlans.Alternative.Promoted.live_write,
    GI.Graph.FirstPlans.Alternative.Promoted.live_write] at h
  exact h

end GI.Quartic.Large.Replay
