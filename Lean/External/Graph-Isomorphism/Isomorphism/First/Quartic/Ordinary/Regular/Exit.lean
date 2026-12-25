module

public import Isomorphism.First.Quartic.Ordinary.Regular.Ports
public import Isomorphism.First.Quartic.First.Replay.Advance

@[expose] public section

/-!
# Physical upper-intersection route

The stopping test consumes a measured frame. It either retains it for
a recursive child or emits a short question. Only the terminal case
requires decoding. The original frame is saved for that purpose and
the caller's suffix is restored on both paths.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Exit

open GI.RAM GI.RAM.OrdinaryControl GI.Quartic.Large.Replay
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Channel Batch Eval)

def code (k : ℕ) (probe process : Program) : Block :=
  .seq (.basic (archive (34+k))) (.seq (.basic probe)
    (choose (.seq (.basic (release (34+k))) descend)
      (.seq submit (.seq (.basic (advance (34+k))) (.basic process)))))

variable {k d : ℕ}

theorem archive_run (v w : Bits) : Batch (archive (34+k)) (held (k := k) (d := d) v w)
    (held v (record v w)) (30*v.length+13) := by
  intro a
  have e (i : ℕ) (h : 1 ≤ i) (h' : i ≤ 2) : (held v w a).reg i = [] := by
    rw [held,State.set_other _ (by omega : i ≠ 0),
      State.set_other _ (by omega : i ≠ 34+k)]
    exact a.ports.1 i (by omega)
  have h := archive_exec (held v w a) (show 2 < 34+k by omega)
    (e 1 le_rfl (by decide)) (e 2 (by decide) le_rfl) v (by simp [held])
  rw [held_eq,State.set_here,State.set_set] at h
  rw [held_eq,held_eq]
  exact h.within

theorem release_run (v w : Bits) : Batch (release (34+k)) (held (k := k) (d := d) v (record v w))
    (held v w) (18*v.length+11) := by
  intro a
  rw [held_eq,held_eq]
  exact (release_exec (slot v a) (show 2 < 34+k by omega)
    (by simp [slot,a.ports.1 1 (by decide)]) (by simp [slot,a.ports.1 2 (by decide)]) v w).within

theorem advance_run (v r w : Bits) :
    Batch (advance (34+k)) (held (k := k) (d := d) r (record v w))
      (held (record r v) w) (26*v.length+37*r.length+43) := by
  intro a
  rw [held_eq,held_eq]
  exact advance_exec a.base (show 19 < 34+k by omega)
    (a.ports.1 0 (by decide)) (a.ports.1 1 (by decide))
    (a.ports.1 2 (by decide)) (a.ports.1 19 (by decide)) r v w

variable {X : Type*} {C : Channel X (Context k d)} (hs : C.stop = 35+k)
    (hr : C.saved = 34+k) (x : X) {v r z u : Bits} {i j : ℕ} {probe process : Program}

include hs hr in
theorem recursive (w : Bits) (request : C.request x = slot (true :: false :: v))
    (answer : C.reply x = slot r)
    (test : Batch probe (held (k := k) (d := d) v (record v w))
      (held (false :: v) (record v w)) i) :
    Eval C (code k probe process) (held v w) (held r w) [x] (48*v.length+35+i) := by
  rw [show 48*v.length+35+i = 1+(30*v.length+13)+(1+i+(3+(1+(18*v.length+11)+5))) by omega]
  exact (Eval.basic (archive_run v w) (held_clean hs _ _)).seq
    ((Eval.basic test (held_clean hs _ _)).seq
      (choose_left hs ((Eval.basic (release_run v w) (held_clean hs _ _)).seq
        (descend_run hs hr x w request answer))))

include hs hr in
theorem terminal (w : Bits) (request : C.request x = slot (false :: z))
    (answer : C.reply x = slot r)
    (test : Batch probe (held (k := k) (d := d) v (record v w))
      (held (true :: z) (record v w)) i)
    (finish : Batch process (held (k := k) (d := d) (record r v) w) (held u w) j) :
    Eval C (code k probe process) (held v w) (held u w) [x]
      (56*v.length+37*r.length+66+i+j) := by
  rw [show 56*v.length+37*r.length+66+i+j =
      1+(30*v.length+13)+(1+i+(3+(1+3+(1+(26*v.length+37*r.length+43)+j)))) by omega]
  have h := (Eval.basic (advance_run v r w) (held_clean hs _ _)).seq
    (Eval.basic finish (held_clean hs _ _))
  exact (Eval.basic (archive_run v w) (held_clean hs _ _)).seq
    ((Eval.basic test (held_clean hs _ _)).seq
      (choose_right hs ((submit_run hs hr x _ request answer).seq h)))

end GI.Quartic.OrdinaryRAM.Regular.Exit

