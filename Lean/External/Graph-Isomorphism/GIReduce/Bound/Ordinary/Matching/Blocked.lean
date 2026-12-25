module

public import GIReduce.Bound.Ordinary.Matching.Perform
public import GIReduce.Bound.Ordinary.Layers.Blocked

@[expose] public section

/-!
# What remains after projected matching

A stopped perfect step must be wide. In addition some generator
of a side kernel moves the recovered coordinates, and the log
order of the product of the two coordinate images exceeds an
applicable top allowance. These failures are simultaneous.
-/

namespace GI.Faithful.Ordinary.Matching

open GI.Faithful.Layer GI.Simple

variable {d a : ℕ} {j : Internal d} {F : Frame j} {hd : 5 ≤ d}
    {c : Rules} {ord : ExceptionalOrder.{0} d a} {B U : Slice (j.single hd).J}

structure Blocked (F : Frame j) (hd : 5 ≤ d) (c : Rules) (ord : ExceptionalOrder.{0} d a) :
    Prop extends Layers.Blocked F hd c where
  afterMatching : ¬Fits F hd c ord

theorem blocked (h : F.Hard hd c) (hf : ¬Fits F hd c ord) : Blocked F hd c ord :=
  ⟨⟨h,fun he => hf (fits_of_mixed F hd c ord he)⟩,hf⟩

namespace Blocked

variable (h : Blocked F hd c ord)

def obstacle (h : Blocked F hd c ord) : Obstacle F hd c ord (start F hd c ord).last :=
  (start F hd c ord).obstruction
    (fun he => h.afterMatching (fits_of_reached F hd c ord he))

theorem width : (start F hd c ord).last.width h.obstacle.z.upper ≤ Nat.card F.project.range :=
  (Stairs.width_mono (Slice.start (j.single hd).J) _ _ (F.goal hd)
    (start F hd c ord).ascending h.obstacle.z.strict.le h.obstacle.z.small).trans_eq (F.width hd)

theorem elementary (hm : F.m ≤ c.base.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1)) :
    Nonempty ((start F hd c ord).last.VectorLayer h.obstacle.z.upper) ∧
      (d+2+Nat.clog 2 (j.single hd).measure)^c.index <
        Nat.clog 2 ((start F hd c ord).last.width h.obstacle.z.upper) := by
  cases h.obstacle.reason with
  | vector v hv => exact ⟨⟨v⟩,hv⟩
  | chief w hw _ =>
    exfalso
    apply hw.not_ge
    rw [F.meanCount_eq,Nat.mul_comm]
    exact w.multiplicity_le.trans ((Nat.clog_mono_right 2 h.width).trans
      (F.kernelLog_mean.trans (Nat.mul_le_mul_right _ hm)))

end Blocked

def moves (w : PerfectStep B U) (ord : ExceptionalOrder.{0} d a) (F : Frame j)
    (x : GeneratorCoset (j.single hd).Source) : Prop :=
  let t := j.single hd
  ∃ g ∈ kernel t.faithful t.faithful_injective (slots F hd) x, representation w ord g ≠ 1

theorem failure (w : PerfectStep B U) (h : ¬Available F c w ord) :
    (moves w ord F (j.single hd).left ∨ moves w ord F (j.single hd).right) ∧
    ((F.topLog + F.mean + 1) * c.ambient.eval (Scales.mk d).P (Nat.clog 2 j.measure+1)
      < Nat.clog 2 (Nat.card (model w ord).Q) ∨
      (F.topLog = 0 ∧ (d+2+Nat.clog 2 j.measure)^c.index <
        Nat.clog 2 (Nat.card (model w ord).Q))) := by
  rw [Available,not_or] at h
  constructor
  · have hn := h.1
    simp only [ready,Bool.and_eq_true,determined,List.all_eq_true,decide_eq_true_eq] at hn
    unfold moves
    simpa only [not_forall,exists_prop] using not_and_or.mp hn
  · have hn := h.2
    rw [Affordable,F.topCount_eq,F.meanCount_eq,Problem.order_eq] at hn
    exact (not_and_or.mp hn).imp lt_of_not_ge (fun he =>
      ⟨(not_imp.mp he).1,lt_of_not_ge (not_imp.mp he).2⟩)

end GI.Faithful.Ordinary.Matching
