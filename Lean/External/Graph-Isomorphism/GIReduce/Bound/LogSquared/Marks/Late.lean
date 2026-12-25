module

public import GIReduce.Bound.LogSquared.Marks.Reset

@[expose] public section

/-!
# Late recursive edges on the original letter action

Both recovery tasks and the common comparison can start at a
duplicated frame. Each edge is paid directly at its parent.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Marks
open GI.Height GI.Faithful GI.Faithful.Ordinary GI.Faithful.Rows
open GI.Tables.Fixed GI.Simple
variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.LogSquared.Wide.Track
variable {F} {e a : ℕ} {u v : Internal d} {R : Frame u} {H : Frame v}

open GI.Faithful.Linked
variable (main : GI.CFSG) (he : 0 < e) (entry : R.Entry F)
include he entry

theorem charge_late :
    F.degree + F.markCount true ≤ R.degree + 2*(Wide.Track.weight d e * R.taskMass) := by
  apply Nat.add_le_add entry.degree
  apply (late_marks F).trans
  rw [mul_left_comm 2]
  exact Nat.mul_le_mul (Nat.le_self_pow he.ne' _) ((F.active_mass true).trans entry.mass)

include main

theorem common (x : F.RowSource) (h : x.Contains true)
    (C : (x.presented true).Common) (T : C.presented.Cuts)
    (A B : GeneratorCoset C.group) (hp : T.Cheap F.taskPotential)
    (hm : 0 < (T.frame A B).taskMass) :
    Edge d (Wide.Track.weight d e) (ordinary R) (ordinary (T.frame A B)) :=
  reset (x.meeting_edge C T A B main.aut.order main.factors h hp entry hm)
    (charge_late he entry)

theorem joined (s : F.Stage true) (w : GeneratorCoset (j.cover.group × j.cover.group))
    (J : s.Joined w) (t : J.Ticket) (hm : 0 < t.frame.taskMass) :
    Edge d (Wide.Track.weight d e) (ordinary R) (ordinary t.frame) := by
  have h := s.joined_edge w J main.aut.order main.factors t hm
  have ht : Tasks.Label.Step t.frame.taskLabel R.taskLabel :=
    ⟨h.step.1,(show t.frame.taskPotential + 1/2^15 ≤ F.taskPotential from h.step.2).trans
      entry.potential⟩
  apply Edge.expansion ht (by intro hh; cases hh)
    (h.localOrder.trans entry.order) (h.top.trans entry.top)
  apply Growth.reset _ (h.degree.trans entry.degree) t.frame.slotWidth_le
  · cases t <;> exact charge_late he entry
  apply (s.joined_mass w J main.factors t).trans
  apply (Nat.mul_le_mul_left _ ((F.active_mass true).trans entry.mass)).trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ ((by decide : 20480*2 ≤ 2^49).trans GI.CFSG.Scale.massGrowth_ge)

end GI.LogSquared.Marks
end
