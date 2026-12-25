module

public import Isomorphism.First.Quartic.Ordinary.Suspension.Plan

@[expose] public section

/-!
# One source interval followed by one control transition

Bounds on the slot and the saved word follow directly from execution.
The induction never needs a bound on an unconsumed external reply.
-/

namespace GI.Quartic.OrdinaryRAM.Suspension

open GI.RAM GI.RAM.QuarticSuspension GI.RAM.FrameTable.Promotion
open GI.Graph.FirstPlans.Alternative.Candidate.Source

variable {k d : ℕ} {B : Block} {s : State}

variable {h : Head} {c : Control k} {r : Caller}
    {n m cap : ℕ} {x w : Bits} {e : Call}

abbrev Emits (k d : ℕ) (B : Block) (h : Head) (e : Call) (w : Bits) (n : ℕ) :=
  Batch (h.code k B) (h.store k d) ((channel k d).pause e w) n

abbrev Returns (k d : ℕ) (B : Block) (h : Head) (y : Bits) (n : ℕ) :=
  Batch (h.code k B) (h.store k d) (slot y) n

theorem limits (hs : Ready k d s) (run : Emits k d B h e w n) :
    e.arg.length + 1 ≤ h.word.length + n ∧ w.length ≤ h.saved.length + n := by
  let a := context hs [] []
  have h₀ := Driver.register_length (run a) 0
  have hw := Driver.register_length (run a) (34+k)
  rw [h.word_read] at h₀
  rw [h.saved_read] at hw
  constructor
  · simpa [channel,Channel.pause,Channel.before,slot,show 0 ≠ 35+k by omega,
      show 0 ≠ 34+k by omega] using h₀
  · simpa [channel,Channel.pause,Channel.before] using hw

theorem output_length (hs : Ready k d s) (run : Returns k d B h x n) :
    x.length ≤ h.word.length + n := by
  let a := context hs [] []
  have h₀ := Driver.register_length (run a) 0
  rw [h.word_read] at h₀
  simpa [slot] using h₀

theorem interval (hs : Ready k d s) (a z : Bits) {v : Stores (Context k d)} {t : State}
    (run : Batch (h.code k B) (h.store k d) v n)
    (ctrl : RunsTo c.react (v (context hs a z)) t m)
    (hn : n ≤ cap) (hm : m ≤ 64*(1+cap+cap)) :
    Segment c B (h.live k s a z) t (price cap) := by
  apply (Segment.one (h.free hs a z) ((h.code_run hs a z run).seq ctrl)).mono
  unfold price
  omega

theorem emit_step (hs : Ready k d s) (a z : Bits) {t : State}
    (run : Emits k d B h e w n)
    (ctrl : RunsTo c.react (paused k s a z (e.child :: e.arg) w) t m)
    (hn : n ≤ cap) (hm : m ≤ 64*(1+cap+cap)) :
    Segment c B (h.live k s a z) t (price cap) :=
  interval hs a z run ctrl hn hm

theorem return_step (hs : Ready k d s) (a : Bits)
    (run : Returns k d B h x n) (hn : n ≤ cap) (hr : r.size ≤ cap) :
    Segment c B (h.live k s a r.stack) (r.returned k s a x) (price cap) := by
  cases r with
  | root => exact interval hs a [] run (c.finish s hs.quiet a x) hn (by omega)
  | parent w z =>
    change w.length ≤ cap at hr
    exact interval hs a (push w z) run (c.back s hs.quiet a z x w) hn (by omega)

theorem done (hs : Ready k d s) (run : Returns k d B h x n) :
    Solves c B s h x [] (n+1) := by
  intro pre rest he tail ht r cap ok
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp he.symm
  refine ⟨r.returned k s tail x,?_,rfl,fun _ => ?_⟩
  · exact (return_step (c := c) hs tail run (by have := ok.time; omega) ok.parent).mono
      (Nat.le_mul_of_pos_right _ (by omega))
  · have := output_length hs run
    omega

end GI.Quartic.OrdinaryRAM.Suspension
