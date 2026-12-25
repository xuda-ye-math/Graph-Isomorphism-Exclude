module

public import Isomorphism.SingleExponential.Ordinary.Entry.Branch

@[expose] public section

/-!
# One chronological replay for both physical entries

The cutoff calculation and the positive return share the prescribed
kernel traversal. The mixed program starts from the original history
only when the endpoint test fails.
-/

noncomputable section

namespace GI.SingleExponential.Frames

open GI.RAM GI.RAM.FrameTable.Promotion GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large
open GI.Quartic.Large.Linear.Engine (Traversal traversal)
open GI.Quartic.Large.Replay (Reached start record record_length event)
open GI.RAM.First.Quartic.Inflation.Solvable (Solver)

variable {p : Rules} {A : Family p} {k : ℕ} (W : Traversal) (R : MixedMachine k A)

theorem replay_run (d : ℕ) (hd : 5 ≤ d) (j : Internal d) (F : Frame j)
    (he : F.Exact) (entry : Entry F) (hc : j.Compact)
    (f : Linear.Answers F (rules p)) (hf : ∀ z : F.Request (rules p), z.val.Good (f z)) :
    let root := (solver (A d hd)).expand j F he
    ∀ v q, Reached f root v q → ∀ s : State, Ports (6+k) s → s.reg 26 = Codec.nat.put d →
      RunsTo (program W R) (s.set 0 v) (s.set 0 (event q))
        (coefficient W R * (2+d+root.localCost f+v.length)^exponent W R) := by
  intro root v q hq s hs hd'
  have hv := body_visit f (A d hd) he hq
  have history : Linear.History (shortWord F) v := Linear.history hv .initial
  have cost : root.localCost f = reserve j := charge _ _ _ _
  rw [cost]
  let t := 2+d+reserve j+v.length
  let u := 2+d+reserve j+(shortWord F).length
  have ht : 1 ≤ t := by unfold t; omega
  have hu : u ≤ t := Nat.add_le_add_left history.length.le _
  have hp := probe_run W hd entry s hs hd' v
  dsimp only at hp
  by_cases h : F.Reached hd
  · rw [mark,ite_eq_left h] at hp
    let z := question p F h
    rcases (exit_visit f (A d hd) he h).mp hv with ⟨hi,ho⟩ | ⟨hi,ho⟩
    · rw [hi] at hp
      change RunsTo _ _ _ (coefficient W R * t ^ exponent W R)
      rw [hi,ho]
      apply (Linear.initial_run hs hp).mono
      apply le_trans _ (price W R ht hu le_rfl)
      have hl : (false :: shortWord F).length ≤ t := by
        change (start F).length ≤ t
        rw [← hi]
        unfold t
        omega
      unfold u
      omega
    · let y : (F.question hd).pureTop.Reply := f z
      let r := (F.question hd).pureTop.wireReply y
      let w := 2+d+reserve j+(shortWord F).length+r.length
      change v = record r (false :: shortWord F) at hi
      have hw : w ≤ t := by
        unfold w t
        rw [hi,record_length,List.length_cons]
        omega
      have ha := restore_run W hd entry s hs hd' y (hf z)
      rw [hi] at hp
      change RunsTo _ _ _ (coefficient W R * t ^ exponent W R)
      rw [hi,ho]
      apply (Linear.answer_run hs hp ha).mono
      apply le_trans _ (price W R ht hu hw)
      have hl : (record r (false :: shortWord F)).length ≤ t := by
        rw [← hi]
        unfold t
        omega
      unfold u w
      have hx : (shortWord F).length ≤ t := by unfold u at hu; omega
      unfold r at *
      omega
  · rw [mark,ite_eq_right h] at hp
    have hr := R.run d hd j F he entry hc h (narrow f) (fun z => hf (widen F z)) v (event q)
      ((mixed_visit f (A d hd) he h).mp hv) s hs hd'
    apply (Linear.hard_run hs history hp hr).mono
    apply le_trans _ (price W R ht hu le_rfl)
    have hl : v.length ≤ t := by unfold t; omega
    change 32*v.length+16+(probe W k).A*u^(probe W k).b+R.C*t^R.b ≤ _
    omega

def replay (solve : Solver) :
    Entry.Replay k (fun d hd => solver (A d hd)) where
  code := program (traversal solve) R
  A := coefficient (traversal solve) R
  b := exponent (traversal solve) R
  run := replay_run (traversal solve) R

end GI.SingleExponential.Frames
