module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Height.Joined.Answer

@[expose] public section

/-!
# Instantiating the bilateral restoration at the late stage

Both sides are built from the given aligned upper answer. No
denominator certificate is an input. The expanded intersection is
the sole nonordinary row problem. The two restoration requests
return the exact original goal with a bounded answer list.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Stage

open GI.Height GI.Faithful.Linked

variable {d : ℕ} {j : Internal d} {F : Frame j} (s : F.Stage true)
    (w : GeneratorCoset (j.cover.group × j.cover.group))

abbrev Joined := (s.left w).Join (s.right w) F.taskPotential

def joined (models : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor) :
    s.Joined w where
  first := (s.source w).lateInput (s.left w) models estimates (s.contains w) (s.left_aligned w)
  second := (s.source w).lateInput (s.right w) models estimates (s.contains w) (s.right_aligned w)

abbrev PairedRows := (s.left w).Product (s.right w)

variable (J : s.Joined w) (fee : ℕ) (z : Answer (s.PairedRows w)) (f : J.Answers)

def expandedGoal := J.expanded (s.twist w)

theorem joined_exact (hz : values z = s.expandedGoal w J)
    (hf : ∀ q ∈ (J.answer fee z).requests f, q.job.Good (f q)) :
    (Job.rows (s := s) w).Good ((J.answer fee z).run f) :=
  J.answer_exact (s.twist w) fee z f hz hf

theorem joined_short :
    Tables.Compact (j.degree+j.degree) ((J.answer fee z).run f) :=
  J.answer_short fee z f

theorem joined_mass (models : GI.CFSG.Factors) (q : J.Ticket) :
    q.frame.taskMass ≤ 20480*F.activeMass true := by
  cases q with
  | first y =>
    exact (s.source w).late_restoration_mass (s.left w) J.first
      (y.project (MonoidHom.fst (s.left w).projection.hull (s.right w).projection.hull))
      models (s.contains w)
  | second y =>
    exact (s.source w).late_restoration_mass (s.right w) J.second
      (y.project (MonoidHom.snd (s.left w).projection.hull (s.right w).projection.hull))
      models (s.contains w)

theorem joined_total (models : GI.CFSG.Factors) :
    (((J.answer fee z).requests f).map (fun q => q.frame.taskMass)).sum ≤
      2*(20480*F.activeMass true) :=
  (Query.map_sum_le _ _ _ (fun q _ => s.joined_mass w J models q)).trans
    (Nat.mul_le_mul_right _ (J.answer_price fee z f).2)

end GI.Faithful.Ordinary.Frame.Stage
