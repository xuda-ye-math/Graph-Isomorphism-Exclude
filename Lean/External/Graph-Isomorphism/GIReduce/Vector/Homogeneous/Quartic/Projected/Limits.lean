module

public import GIReduce.Vector.Homogeneous.Quartic.Projected.Quota
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Paired
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Top

@[expose] public section

/-!
# Admissibility of all ordinary requests from the projected table

The packet budget comes from the first of the three matching widths.
The bound on top order is paid directly by the path increase, before
using the local row allowance of the paired comparison.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic.FullAttachment

open GI.Bound GI.Simple GI.Faithful.Linked

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}
    {q : Rules} (a : FullAttachment R t e) (S : Core t hd k)
    (budget : Bounds t e (lateTable t) q) (h : a.gate)

include S budget in
theorem projectedLimits :
    Ordinary.Table.Limits R t.rules t.rates a.projectedTop (a.projectedTable h) := by
  let p := OrbitSolver.domain t
  have fit := paired (budget.late j)
  have U := (Paired.supplied t.a p t.depth t.rates j).widen
    (fit.toRulesWithin.trans (t.other_within j))
  have hm := a.projectedMeasure S budget.paths h
  have ht := a.top_bound S.models S.estimates budget.paths
  refine ⟨?_,?_,?_,?_⟩
  · apply le_trans _ U.support.bits
    rw [Matching.bits,Matching.packet_eval,Monomial.substitute_eval]
    exact Nat.pow_le_pow_left (Monomial.mono_size _ _ hm) _
  · apply ht.trans
    apply le_trans _ (Nat.mul_le_mul_left _ U.room)
    rw [Raised.ambient,Monomial.product_eval]
    apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _
      (Monomial.pos _ (Scales.mk d).P_pos (Nat.succ_pos _))))
    apply le_trans _ (Nat.mul_le_mul_left _ (Raised.increase_eval j t.depth))
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add (by unfold Frame.scale; omega)
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  · apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos R.maxLog))
    apply le_trans _ U.support.degree
    apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos (Frame.log_pos j))
    rw [Monomial.substitute_eval]
    refine Nat.add_le_add (Monomial.mono_size _ _ ?_) (by simp [Monomial.eval])
    rw [Matching.logs,Monomial.eval,pow_one]
    exact (Matching.packet _).log_substitute _ hm
  intro hz
  rw [hz,Nat.zero_add] at ht
  exact ht.trans (Nat.pow_le_pow_right
    ((by decide : 0 < 2).trans_le (CurrentTop.parameter_min _ _)) U.index)

end GI.Faithful.Ordinary.Frame.Quartic.FullAttachment
