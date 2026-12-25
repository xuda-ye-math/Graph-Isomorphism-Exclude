module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Height.Second.Equations
public import GIReduce.Bound.Ordinary.Enlarge.Dispatch.Cost
public import GIReduce.Bound.Ordinary.Enlarge.Dispatch.UpperPath

@[expose] public section

/-!
# Positive ordinary children in the two-stage reduction

A final upper quotient keeps the original slot record. An early row
restoration may reset the record. Both kinds of children are compressed,
exact and strictly lower in rank, even on traces with invalid answers.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Height GI.Tasks GI.Bound

variable {d a : ℕ} {j : Internal d} (F : Frame j) (ht : F.Exact) (hd : 5 ≤ d)

inductive Transfer where
  | upper {u : Internal d} (H : Frame u) {copies : ℕ}
      (edge : F.UpperEdge H copies) (hc : copies ≤ 4) (unfinished : ¬ H.Reached hd)
  | restore (w : GeneratorCoset (j.cover.group × j.cover.group))
      (q : (F.earlyStage ht).Child w hd)

namespace Transfer

variable {F ht hd}

noncomputable def job : F.Transfer ht hd → Internal d
  | .upper (u := u) _ _ _ _ => u
  | .restore _ q => q.val.job

noncomputable def frame : (t : F.Transfer ht hd) → Frame t.job
  | .upper H _ _ _ => H
  | .restore _ q => q.val.frame

abbrev Reply (t : F.Transfer ht hd) := t.job.Reply

theorem compact (t : F.Transfer ht hd) : t.job.Compact := by
  cases t with
  | upper _ e _ _ => exact e.compact
  | restore _ q => exact q.val.compact

theorem exact_frame (t : F.Transfer ht hd) : t.frame.Exact := by
  cases t with
  | upper _ e _ _ => exact e.exact ht
  | restore _ q => exact q.val.exact_frame

theorem unfinished (t : F.Transfer ht hd) : ¬ t.frame.Reached hd := by
  cases t with
  | upper _ _ _ hn => exact hn
  | restore _ q => exact q.property

theorem positive (t : F.Transfer ht hd) : 0 < t.frame.taskMass :=
  t.frame.unfinished_mass hd t.unfinished

theorem step (t : F.Transfer ht hd) (models : GI.CFSG.Factors)
    (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor) : Label.Step t.frame.taskLabel F.taskLabel := by
  cases t with
  | upper H e _ hn => exact e.step (H.unfinished_mass hd hn)
  | restore w q =>
    exact Stage.child_step w q.val models estimates ((F.earlyStage ht).child_positive w hd q)

theorem lower (t : F.Transfer ht hd) (models : GI.CFSG.Factors)
    (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor) : t.frame.taskLabel.rank < F.taskLabel.rank :=
  Label.next_rank (x := F.taskLabel) (by intro he; cases he) (.first (t.step models estimates))

theorem controls (t : F.Transfer ht hd) :
    t.frame.topLog ≤ F.topLog ∧ t.frame.maxLog ≤ F.maxLog := by
  cases t with
  | upper _ e _ _ => exact ⟨e.top.le,e.localOrder⟩
  | restore w q => exact (F.earlyStage ht).child_controls w q.val

end Transfer

namespace UpperEdge

variable {F} {u : Internal d} {H : Frame u} {copies : ℕ}
    (edge : F.UpperEdge H copies) (hc : copies ≤ 4)

include edge hc

theorem in_scope (a : ℕ) :
    u.measure ≤ (Stage.ticketMeasure a).eval (Scales.mk d).P j.measure := by
  rw [Stage.ticketMeasure,Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
  exact (edge.polynomial hc).trans (Nat.pow_le_pow_left (Stage.measure_le a) 15)

theorem exit_bits {r : Tables.Rates} {c : Rules} (U : Stage.Resources a r c j) :
    packetPrice.eval (Scales.mk d).P u.measure ≤ c.prices.bits.eval (Scales.mk d).P j.measure := by
  refine le_trans ?_ U.exit
  rw [Stage.exitBits,Monomial.substitute_eval]
  exact Monomial.mono_size _ _ (edge.in_scope hc a)

include hd in
theorem exit_work (a e : ℕ) :
    (returnPrice e).eval (Scales.mk d).F u.measure ≤
      (Stage.exitWork a e).eval (Scales.mk d).F j.measure := by
  rw [Stage.exitWork,Monomial.substitute_eval]
  exact Monomial.mono_size _ _ ((edge.in_scope hc a).trans
    ((Stage.ticketMeasure a).work_eval (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _))

end UpperEdge

theorem Transfer.size {F ht hd} (t : Transfer (j := j) F ht hd) (ord : ExceptionalOrder.{0} d a) :
    t.job.measure ≤ (Stage.ticketMeasure a).eval (Scales.mk d).P j.measure := by
  cases t with
  | upper _ e hc _ => exact e.in_scope hc a
  | restore w q => exact (F.earlyStage ht).child_size w ord q.val

end GI.Faithful.Ordinary.Frame
