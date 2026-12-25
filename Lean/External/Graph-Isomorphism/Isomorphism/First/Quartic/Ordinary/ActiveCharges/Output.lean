module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.ActiveCharges.Late
public import Isomorphism.First.Quartic.Ordinary.ActiveCharges.Compact

@[expose] public section

/-!
# All reached replies to the visible layer program

The two-copy frame costs a tenth power of the current measure. The
reply bound inside that frame also covers the direct and early cases.
No bound on an incoming row list or on the length of the dialogue is
needed.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ActiveCharges

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Tasks


variable (a : Site)

set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096

theorem directShort (q : a.y.frame.LateJob a.y.exact a.hd a.k) :
    lateShort q (a.answer (.direct q)) := by
  cases q with
  | affine => trivial
  | layer q =>
    cases q with
    | upper => trivial
    | paired => trivial
    | rows w => exact last a w

theorem doubleShort (z : GeneratorCoset a.y.frame.Fiber)
    (q : (a.y.frame.originalFrame z).LateJob (a.y.frame.original_top a.y.exact z) a.hd a.k) :
    lateShort q (a.answer (.double z q)) := by
  cases q with
  | affine => trivial
  | layer q =>
    cases q with
    | upper => trivial
    | paired => trivial
    | rows w => exact copy a z w

private theorem early_short (w : GeneratorCoset (a.y.job.cover.group × a.y.job.cover.group)) :
    Tables.Compact (a.y.job.degree+a.y.job.degree) (a.answer (.rows w)) := by
  have h := first a w
  unfold Site.answer Site.leg
  erw [Raised.Kit.pick.eq_def]
  simp only [CompactBody,Site.early,Branch.Fragment.price,Branch.Fragment.adapt] at h ⊢
  exact h

theorem reply (hf : ∀ z : a.R.Request a.t.rules, z.val.Good (a.f z))
    (q : a.Job) (hq : q ∈ a.path) :
    (visibleFormat.visibleOutput a.j.measure a.answer q).length ≤ a.y.job.measure^3950 := by
  have hm := (show 1 ≤ 16 by decide).trans a.y.job.min_measure
  have good := a.good hf q hq
  cases q with
  | direct y =>
    exact (late a.j.measure y (a.answer (.direct y)) good (directShort a y)).trans
      (Nat.pow_le_pow_right hm (by decide : 395 ≤ 3950))
  | rows w =>
    have hr := rows (a.y.frame.earlyStage a.y.exact) w (a.answer (.rows w)) (early_short a w)
    simp only [Format.visibleOutput,Format.visibleWord,visibleFormat,VisibleRows.payload]
    exact hr.trans (Nat.pow_le_pow_right hm (by decide : 5 ≤ 3950))
  | double z y =>
    have h := (a.y.frame.original_size z).trans (pairSize a.y.job)
    exact (late a.j.measure y (a.answer (.double z y)) good (doubleShort a z y)).trans
      ((Nat.pow_le_pow_left h 395).trans_eq (pow_mul _ 10 395).symm)

theorem output : ∃ A b : ℕ, ∀ a : Site,
    (∀ z : a.R.Request a.t.rules, z.val.Good (a.f z)) →
    ∀ q ∈ a.path, (visibleFormat.visibleOutput a.j.measure a.answer q).length ≤
      A*(2+a.d+a.y.job.measure+GI.Enumeration.workScale a.d+a.cost)^b := by
  refine ⟨1,3950,fun x hf q hq => ?_⟩
  rw [one_mul]
  exact (reply x hf q hq).trans (Nat.pow_le_pow_left (by omega) _)

end GI.Quartic.OrdinaryRAM.Regular.ActiveCharges
