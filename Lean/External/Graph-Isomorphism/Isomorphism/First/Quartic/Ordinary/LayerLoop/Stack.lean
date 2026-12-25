module

public import Isomorphism.First.Quartic.Ordinary.Regular.Ports
public import Isomorphism.First.Quartic.First.Replay.Advance

@[expose] public section

/-!
# Transcript storage on the ordinary schedule channel

Only the saved register survives the call. All initial and final
suffixes are empty. The bit following the local event tag is opaque
to these operations.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Stack

open GI.RAM GI.RAM.FrameTable.Promotion GI.Quartic.Large.Replay
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Batch)

variable {m d : ℕ}

theorem ports (a : Context m d) (w : Bits) :
    Ports (6+(3+m)) (a.base.set (34+m) w) := by
  constructor
  · intro i hi
    rw [State.set_other _ (by omega : i ≠ 34+m)]
    exact a.ports.1 i hi
  intro i hi
  rw [State.set_other _ (by omega : i ≠ 34+m)]
  exact a.ports.2 i (by omega)

theorem degree (a : Context m d) (w : Bits) :
    (a.base.set (34+m) w).reg 26 = Codec.nat.put d := by
  rw [State.set_other _ (by omega : 26 ≠ 34+m)]
  exact a.degree

theorem archive (v : Bits) :
    Batch (Large.Replay.archive (34+m)) (slot (k := m) (d := d) v)
      (held v (record v [])) (30*v.length+13) := by
  rw [held_eq]
  intro a
  have h := archive_exec (slot v a) (show 2 < 34+m by omega)
    (a.ports.1 1 (by decide)) (a.ports.1 2 (by decide)) v (State.set_here ..)
  rw [slot_free _ a _ le_rfl] at h
  exact h.within

theorem advance (r v : Bits) :
    Batch (Large.Replay.advance (34+m)) (held (k := m) (d := d) r (record v []))
      (slot (record r v)) (26*v.length+37*r.length+43) := by
  rw [← held_empty (record r v),held_eq,held_eq]
  intro a
  have h := a.ports.1
  exact advance_exec a.base (show 19 < 34+m by omega)
    (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide)) (h 19 (by decide)) r v []

theorem release (r v : Bits) :
    Batch (Large.Replay.release (34+m)) (held (k := m) (d := d) r (record v []))
      (slot r) (18*v.length+11) := by
  rw [← held_empty r,held_eq,held_eq]
  intro a
  exact (release_exec (slot r a) (show 2 < 34+m by omega)
    (a.ports.1 1 (by decide)) (a.ports.1 2 (by decide)) v []).within

theorem pop (b : Bool) (r w : Bits) :
    Batch (.op (.pop 0)) (held (k := m) (d := d) (b::r) w) (held r w) 1 :=
  fun _ => OrdinaryControl.discard_run _ _ _

theorem push (b : Bool) (r : Bits) :
    Batch (.op (.push 0 b)) (slot (k := m) (d := d) r) (slot (b::r)) 1 :=
  fun _ => OrdinaryControl.tag_run _ _ _

theorem top (b : Bool) (r w : Bits) (a : Context m d) :
    (Test.top 0).eval (held (b::r) w a) = b := by simp [Test.eval,held]

end GI.Quartic.OrdinaryRAM.Regular.Layers.Stack
