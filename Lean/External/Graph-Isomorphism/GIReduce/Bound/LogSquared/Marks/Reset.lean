module

public import GIReduce.Bound.LogSquared.Marks.Potential
public import GIReduce.Bound.LogSquared.Wide.TrackBound
public import GIReduce.Bound.Height.Meeting.Edge

@[expose] public section

/-!
# Charging a reset to the original task mass

The late stage already uses natural letters. It can retain its
numbering. The early stage uses the filtered display. Direct and
two-copy stages share the same bound at the parent.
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

theorem late_letter (x : F.Active true) : 9 ≤ letters (F.Atom x.val) :=
  Compute.late_large ((F.axisLate_eq x.val).symm.trans x.property)

theorem late_card (x : F.Active true) : (F.alphabet x.val).points.length ≤ d+2 :=
  ((F.alphabet x.val).large_card (late_letter x)).le.trans (letters_bound F _ (late_letter x))

theorem late_marks (F : Frame j) : F.markCount true ≤ (d+2) * F.activeMass true := by
  apply le_trans _ (Nat.mul_le_mul_left _ (F.position_mass true))
  rw [F.mark_sum,F.positionCount_eq,Nat.card_eq_fintype_card]
  refine (Finset.sum_le_sum (fun x _ => late_card x)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_comm]

theorem late_fiber (x : F.RowSource) (r : x.Row true) :
    Nat.card ((x.display true).Fiber r) ≤ (d+2)*F.maxLog := by
  apply le_trans _ (Nat.mul_le_mul_left _ (x.orbit_max true r))
  rw [x.fiber_size,Nat.card_eq_fintype_card]
  refine (Finset.sum_le_sum (fun a _ => late_card a.val)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_comm]

theorem combined (F : Frame j) (main : GI.CFSG) :
    count F false + F.markCount true ≤ span d * F.taskMass := by
  have h₀ := (size F false main).trans (Nat.mul_le_mul_left _ (F.position_mass false))
  have h₁ := (late_marks F).trans (Nat.mul_le_mul_right _
    (show d+2 ≤ span d from Nat.le_self_pow (Nat.succ_ne_zero _) _))
  apply (Nat.add_le_add h₀ h₁).trans
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ F.both_mass

theorem reset (h : R.OrdinaryEdge H a)
    (hc : v.degree ≤ R.degree + 2*(Wide.Track.weight d e * R.taskMass)) :
    Edge d (Wide.Track.weight d e) (ordinary R) (ordinary H) := by
  apply Edge.expansion h.step (by intro hh; cases hh) h.localOrder h.top
  exact Growth.reset (h.mass.trans (Nat.mul_le_mul_right _
    ((by decide : 2^18 ≤ 2^49).trans GI.CFSG.Scale.massGrowth_ge))) h.degree H.slotWidth_le hc

theorem upper {copies : ℕ} (h : R.UpperEdge H copies) (hc : copies ≤ 4)
    (hp : 0 < H.taskMass) :
    Edge d (Wide.Track.weight d e) (ordinary R) (ordinary H) := by
  have he := h.ordinary 0 hc hp
  apply Edge.expansion he.step (by intro hh; cases hh) he.localOrder he.top
  exact Growth.quotient (he.mass.trans (Nat.mul_le_mul_right _
    ((by decide : 2^18 ≤ 2^49).trans GI.CFSG.Scale.massGrowth_ge))) he.degree h.width
    (h.cover.le.trans (Nat.mul_le_mul_right _ (hc.trans
      ((by decide : 4 ≤ 2^49).trans GI.CFSG.Scale.massGrowth_ge))))

end GI.LogSquared.Marks
end
