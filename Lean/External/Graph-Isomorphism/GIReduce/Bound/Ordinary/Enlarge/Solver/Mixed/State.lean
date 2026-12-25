module

public import GIReduce.Bound.Ordinary.Enlarge.Paths.Global
public import GITheory.Bound.Pass.CurrentTop

@[expose] public section

/-!
# Full permutation domains along mixed paths

The full cover can contain points on trivial factors. A bound on
the retained part sizes alone would overlook those points. We keep
both quantities and a squared allowance for reset actions. The
square pays for each new width times the new mass.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

namespace Mixed

structure State where
  label : Label
  mass : ℕ
  width : ℕ
  cover : ℕ
  topDomain : ℕ
  topLog : ℕ
  localLog : ℕ

def ordinary (F : Frame u) : State where
  label := F.taskLabel
  mass := F.taskMass
  width := F.slotWidth
  cover := u.degree
  topDomain := F.degree
  topLog := F.topLog
  localLog := F.maxLog

namespace State

variable (x : State) (A : ℕ)

def volume := x.width * x.mass

def weight := x.topDomain + 2 + A * x.mass

def cost := x.cover + x.volume + (x.weight A)^2

theorem square : x.weight A ≤ (x.weight A)^2 := by
  have h : 0 < x.weight A := by unfold weight; omega
  simpa only [pow_one] using Nat.pow_le_pow_right h (by decide : 1 ≤ 2)

theorem mass_le (h : 0 < A) : x.mass ≤ x.weight A :=
  (Nat.le_mul_of_pos_left _ h).trans (Nat.le_add_left _ _)

theorem domain_le : x.topDomain ≤ x.weight A := by unfold weight; omega

theorem weight_le : x.weight A ≤ x.cost A := (x.square A).trans (Nat.le_add_left _ _)

theorem volume_le : x.volume ≤ x.cost A :=
  (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)

theorem size_le : x.cover + 2 ≤ x.cost A := by
  have h := x.square A
  unfold cost weight at *
  omega

end State

theorem ordinary_volume (F : Frame u) :
    ((ordinary F).volume : ℝ) = F.localRecord.volume := by
  change ((F.slotWidth * F.taskMass : ℕ) : ℝ) = (F.slotWidth : ℝ) * F.taskMass
  exact Nat.cast_mul _ _

theorem ordinary_retained (F : Frame u) :
    F.localRecord.parts.sum ≤ (ordinary F).volume := by
  have h := F.localRecord.degree_le
  rw [← ordinary_volume] at h
  exact_mod_cast h

theorem ordinary_weight (F : Frame u) (A : ℕ) :
    (ordinary F).weight A ≤ u.degree + 2 + A * F.taskMass :=
  Nat.add_le_add_right (Nat.add_le_add_right F.degree_le _) _

end Mixed

end GI.Faithful.Ordinary.Frame
