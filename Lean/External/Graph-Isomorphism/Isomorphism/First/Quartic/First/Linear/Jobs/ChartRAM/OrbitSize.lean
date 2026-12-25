module

public import GIReduce.Bound.Ordinary.Nonprincipal.Cost

@[expose] public section

/-!
# Orbit profile from an order estimate

The orbit chart degree theorem uses the order of a simple group.
Taking this estimate directly lets the installed quartic rules pay
for the profile without a separate estimate for automorphisms.
-/

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j) (w : q.leaf.job.Seed)
    (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f)
    {a : ℕ} (h : Simple.ExceptionalOrder.{0} d a)

open GI.Bound GI.Tables GI.FiniteAlgebra.Transport GI.Vector.Affine.Job.Seed

include hn h in
theorem orbitCount_width_order :
    (q.orbitCounts F w).width ≤ (OrbitSolver.extent a).eval (Scales.mk d).P j.measure := by
  let n := (j.single hd).measure
  let z := orbitScale d a * n
  have hz : n ≤ z := Nat.le_mul_of_pos_left _ (orbitScale_pos d a)
  have hl : 16 ≤ z := q.leaf.size.large.trans hz
  have h₂ := (by decide : 2 ≤ 16).trans hl
  have hm : F.degree ≤ z := by
    have hm := (j.single hd).degree_le
    change j.degree + 1 + 2 ≤ n at hm
    exact F.degree_le.trans ((by omega : j.degree ≤ n).trans hz)
  have hs : orbitScale d a ≤ z :=
    Nat.le_mul_of_pos_right _ ((by decide : 1 ≤ 16).trans q.leaf.size.large)
  have hc := q.leaf.size.degree.trans (Nat.pow_le_pow_left hz 6)
  have hv := q.leaf.size.dimension.trans (Nat.pow_le_pow_left hz 6)
  have hr := (w.orbit_count (q.gamma F) q.leaf.simple hn).trans hv
  have hg := q.leaf.size.gens.trans (Nat.pow_le_pow_left hz 12)
  have hk := (q.gamma_length F).trans (Nat.pow_le_pow_left hz 12)
  have hn' : q.orbitDegree F w ≤ z^9 :=
    (w.orbitChartDegree_bound (q.gamma F) (q.orbitBase F w) q.leaf.simple hn h
      (m := F.degree)).trans
        (Size.plus h₂ (Size.one hm) (Size.plus h₂ hv (Size.mul hv (Size.one hs))))
  rw [OrbitSolver.extent,Perfect.raise_eval]
  apply le_trans _ (Nat.pow_le_pow_left (OrbitSolver.size_bound a j hd) 12)
  have he : z ≤ z^12 := Nat.le_self_pow (by decide) _
  exact max_le (hl.trans he) (max_le (Size.up h₂ hc (by decide)) (max_le (hm.trans he)
    (max_le (Size.up h₂ hr (by decide)) (max_le hg (max_le hk (Size.up h₂ hn' (by decide)))))))

end GI.Faithful.Ordinary.Elementary.Task
