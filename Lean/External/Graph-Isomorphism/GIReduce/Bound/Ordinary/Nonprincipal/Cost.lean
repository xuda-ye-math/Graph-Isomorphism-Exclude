module

public import GIReduce.Bound.Ordinary.Nonprincipal.Units
public import GIReduce.Bound.Ordinary.Nonprincipal.Second

@[expose] public section

/-!
# Bounds on the actual chart and the two preliminary lists

The degree of the chart depends on the total number of simple
factors. Each orbit appears only once. All list size guarantees
precede any assumption of semantic validity.
-/

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j) (w : q.leaf.job.Seed)
    (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f) (ha : ¬ q.topOnly F)

open GI.Bound GI.Tables GI.FiniteAlgebra.Transport

variable (hu : U.group ≤ F.kernel) (he : F.Exact) {c : Rules} {r : Rates} {a : ℕ}
    (H : OrbitSolver.Support c r a j) (T : Tables.Reduction r d)
    (h : Simple.ExceptionalAut.{0} d a) (f : ∀ v : F.Request c, v.val.Reply)

open GI.Vector.Affine.Job.Seed

def orbitCounts : OrbitSolver.Counts where
  cover := Fintype.card (Pair (j.single hd).points)
  top := F.degree
  rows := (w.orbitLayer (q.gamma F)).count
  gens := q.leaf.frame.gens.length
  kernel := (q.gamma F).length
  chart := q.orbitDegree F w

theorem orbitCount_lists (y : q.OrbitQuestion F w) (hy : q.OrbitSizes F w y) :
    y.first.length ≤ (q.orbitCounts F w).left ∧
    y.second.generators.length ≤ (q.orbitCounts F w).right := by
  unfold OrbitSizes at hy
  simp only [orbitListBound,Nat.card_eq_fintype_card] at hy
  exact hy

include hn h

theorem orbitCount_width :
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
    (w.orbitChartDegree_bound (q.gamma F) (q.orbitBase F w) q.leaf.simple hn h.order
      (m := F.degree)).trans
        (Size.plus h₂ (Size.one hm) (Size.plus h₂ hv (Size.mul hv (Size.one hs))))
  rw [OrbitSolver.extent,Perfect.raise_eval]
  apply le_trans _ (Nat.pow_le_pow_left (OrbitSolver.size_bound a j hd) 12)
  have he : z ≤ z^12 := Nat.le_self_pow (by decide) _
  exact max_le (hl.trans he) (max_le (Size.up h₂ hc (by decide)) (max_le (hm.trans he)
    (max_le (Size.up h₂ hr (by decide)) (max_le hg (max_le hk (Size.up h₂ hn' (by decide)))))))

theorem orbitCount_fee (r : Rates) :
    (q.orbitCounts F w).fee r.operation ≤ (OrbitSolver.assembly r a).eval (Scales.mk d).F j.measure := by
  rw [OrbitSolver.assembly,Perfect.raise_eval]
  exact ((q.orbitCounts F w).fee_bound r.operation).trans (Nat.pow_le_pow_left
    ((q.orbitCount_width F w hn h).trans ((OrbitSolver.extent a).work_eval (sc := Scales.mk d)
      ((by decide : 2 ≤ 5).trans hd) _)) _)

theorem orbitCount_request (y : q.OrbitQuestion F w) (hy : q.OrbitSizes F w y) :
    y.first.length ≤ ((OrbitSolver.extent a).eval (Scales.mk d).P j.measure)^8 ∧
    y.second.generators.length ≤ ((OrbitSolver.extent a).eval (Scales.mk d).P j.measure)^7 := by
  obtain ⟨hL,hR⟩ := q.orbitCount_lists F w y hy
  have hw := q.orbitCount_width F w hn h
  obtain ⟨hr,hl,_⟩ := (q.orbitCounts F w).lists
  exact ⟨hL.trans (hl.trans (Nat.pow_le_pow_left hw _)),
    hR.trans (hr.trans (Nat.pow_le_pow_left hw _))⟩

end GI.Faithful.Ordinary.Elementary.Task
