module

public import GIReduce.Bound.Height.Rows.Orbit

@[expose] public section

/-!
# Degree and width of the computed display

Every active position contributes at most a fixed power of the degree
parameter. The number of positions in a single row is charged to one
original local logarithm. The global degree bound uses the actual
bit length of the internal instance.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Simple

variable {d c : ℕ} {j : Internal d} (F : Frame j) (b : Bool)
    (hc : ExceptionalOrder.{0} d c)

theorem axis_sum : Nat.card F.Axis = ∑ i, (F.factors i).maps.length := by
  rw [Axis,Nat.card_sigma]
  exact Finset.sum_congr rfl (fun _ _ => Nat.card_fin _)

theorem position_bound : F.positionCount b ≤ F.m * F.maxLog := by
  rw [F.positionCount_eq]
  apply (Nat.card_le_card_of_injective _ (Subtype.val_injective (p := fun x =>
    F.axisLate x = b))).trans
  rw [F.axis_sum]
  refine (Finset.sum_le_sum (g := fun _ => F.maxLog) (fun i _ =>
    (F.factors_bound i).trans ((Nat.log_le_clog _ _).trans (F.local_le i)))).trans ?_
  simp

theorem maxLog_measure : F.maxLog ≤ j.measure^2 := by
  apply Finset.sup_le
  intro i _
  exact (Nat.clog_mono_right _ (F.Part i).card_le_card_group).trans j.logOrder_le_measure

theorem position_measure : F.positionCount b ≤ j.measure^3 := by
  apply (F.position_bound b).trans
  rw [show j.measure^3 = j.measure * j.measure^2 by ring]
  exact Nat.mul_le_mul (F.count.trans j.header.1) F.maxLog_measure

theorem mark_sum :
    F.markCount b = ∑ a : F.Active b, (F.alphabet a.val).points.length := by
  rw [F.markCount_eq,Mark,Nat.card_sigma]
  exact Finset.sum_congr rfl (fun _ _ => Nat.card_fin _)

include hc

theorem mark_bound :
    F.markCount b ≤ (Scales.mk d).P ^ sparseExponent c 0 * F.positionCount b := by
  rw [F.mark_sum,F.positionCount_eq,Nat.card_eq_fintype_card]
  refine (Finset.sum_le_sum (fun a _ => F.alphabet_bound a.val hc)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_comm]

theorem mark_measure :
    F.markCount b ≤ ((Scales.mk d).P * j.measure) ^ sparseExponent c 0 := by
  rw [mul_pow]
  have hm := j.min_measure
  exact (F.mark_bound b hc).trans (Nat.mul_le_mul_left _ ((F.position_measure b).trans
    (Nat.pow_le_pow_right (by omega) (by unfold sparseExponent; omega))))

namespace RowSource

variable {F} (x : F.RowSource) (r : x.Row b)

theorem fiber_bound :
    Nat.card ((x.display b).Fiber r) ≤ (Scales.mk d).P ^ sparseExponent c 0 *
      Nat.card (x.Orbit b r) := by
  rw [x.fiber_size,Nat.card_eq_fintype_card]
  refine (Finset.sum_le_sum (fun a _ => F.alphabet_bound a.val.val hc)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_comm]

theorem display_bounded : (x.display b).Bounded d (Scales.mk d).P j.measure
    (sparseExponent c 0) F.maxLog where
  degree := F.mark_measure b hc
  width i := (x.fiber_bound b hc i).trans (Nat.mul_le_mul_left _ (x.orbit_max b i))
  classBound := x.points_class b

end RowSource
end GI.Faithful.Ordinary.Frame
