module

public import GITheory.FPT.Ledger
public import GIReduce.Bound.Ordinary.Nonprincipal.Sizing
public import GIReduce.Bound.Height.Meeting.Edge
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Global
public import GIReduce.Abelian.Preliminary.Profile.Edge

@[expose] public section

/-!
# The actual orbit presentation on a mixed path

The new full domain fits the old top domain plus two copies of the
scaled parent mass. The estimate includes equations reached in a
temporary doubled frame. The width allowance is the whole chart.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j) (w : q.leaf.job.Seed)
    (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f) (ha : ¬ q.topOnly F)

open GI.Abelian.Preliminary GI.Faithful.Ordinary.Frame

variable {u : Internal d} {P : Ordinary.Frame u} {a e : ℕ}
    (hl : (F.partSlice (some false)).group ≤ B.group) (ht : U.group ≤ F.leftover.group)
    (entry : P.Entry F) (ord : Simple.ExceptionalOrder.{0} d a)
    (sparse : Simple.sparseExponent a 0 + 2 ≤ e)

def orbitState : Mixed.State :=
  state (q.OrbitFamily F w) (q.orbitWeight F w) (q.top F).range
    (q.orbitDegree F w) (q.orbitDegree F w) F.degree

private theorem scale_le (d : ℕ) (sparse : Simple.sparseExponent a 0 + 2 ≤ e) :
    4 * (Scales.mk d).P ^ Simple.sparseExponent a 0 ≤ Mixed.factor d e := by
  apply le_trans _ (Nat.pow_le_pow_right (Scales.mk d).P_pos sparse)
  rw [pow_add,Nat.mul_comm 4]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Scales.mk d).two_le_P 2)

include hl ht entry ord sparse hn

theorem orbit_reset :
    q.orbitDegree F w ≤ P.degree + 2 * (Mixed.factor d e * P.taskMass) := by
  have h₁ := q.dimension_interval F hl ht
  have h₂ := entry.mass
  have := Nat.mul_le_mul_right P.taskMass GI.CFSG.Scale.massGrowth_ge
  have h₃ : q.leaf.frame.dimension ≤ 4 * P.taskMass := by omega
  have h₄ : q.leaf.frame.dimension * (Scales.mk d).P ^ Simple.sparseExponent a 0 ≤
      Mixed.factor d e * P.taskMass := by
    apply (Nat.mul_le_mul_right _ h₃).trans
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (scale_le d sparse)
  have h₅ := (Nat.le_mul_of_pos_right q.leaf.frame.dimension
    (pow_pos (Scales.mk d).P_pos (Simple.sparseExponent a 0))).trans h₄
  apply (w.orbitChartDegree_bound (q.gamma F) (q.orbitBase F w) q.leaf.simple hn ord
    (m := F.degree)).trans
  rw [two_mul]
  exact Nat.add_le_add entry.degree (Nat.add_le_add h₅ h₄)

theorem orbit_growth : Mixed.Growth (Mixed.factor d e) (Mixed.ordinary P) (q.orbitState F w) := by
  refine Mixed.Growth.reset (x := Mixed.ordinary P) (y := q.orbitState F w)
    (A := Mixed.factor d e) ?_ entry.degree le_rfl (q.orbit_reset F w hn hl ht entry ord sparse)
  have hm := q.orbitMass_interval F w hl ht hn
  have h₂ := entry.mass
  have := Nat.mul_le_mul_right P.taskMass GI.CFSG.Scale.massGrowth_ge
  change q.orbitMass F w ≤ GI.CFSG.Scale.massGrowth * P.taskMass
  omega

omit hl ht entry ord sparse hn in
theorem orbit_local (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f)
    (ha : ¬ q.topOnly F) (hu : U.group ≤ F.kernel) :
    (q.orbitState F w).localLog ≤ F.maxLog := by
  change localBits (q.OrbitFamily F w) ≤ F.maxLog
  unfold localBits
  apply Finset.sup_le
  exact fun O _ => q.orbit_log F w hn ha O hu

end GI.Faithful.Ordinary.Elementary.Task
