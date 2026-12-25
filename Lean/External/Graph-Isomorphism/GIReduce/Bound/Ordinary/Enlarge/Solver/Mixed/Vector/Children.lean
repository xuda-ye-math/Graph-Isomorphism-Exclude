module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Vector.Copy
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Vector.Profile

@[expose] public section

/-!
# Principal children on the actual numbered requests

The support multiplicity comes from the effective layer.
Neither a positive comparison answer nor a valid probe is
needed for any of the three structural edges.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types GI.Abelian.Preliminary
open GI.Faithful.Ordinary.Frame.Mixed
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k A : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)
    (hu : U.group ≤ F.kernel) (ha : ¬ q.topOnly F)

variable {u : Internal d} {R : Ordinary.Frame u}

structure LinearEdges (A : ℕ) (R : Ordinary.Frame u) : Prop where
  compare : ∀ a, Edge d A (ordinary R) (q.compareState F hu ha a)
  probe : ∀ a, Edge d A (ordinary R) (q.probeState F hu ha a)
  preliminary : Edge d A (ordinary R) (q.preliminaryState F hu ha)

theorem supported_preliminary :
    (q.preliminaryState F hu ha).cover ≤
      (q.preliminaryState F hu ha).topDomain + (q.preliminaryState F hu ha).volume := by
  rw [State.volume,q.preliminary_mass]
  change (q.principalChart F hu ha).width ≤ F.degree +
    (q.multiplicity F ha (q.baseType F) * F.slotWidth) * q.principalMass F
  rw [q.principal_width]
  exact Nat.add_le_add_left (q.supported_chart F hu ha) _

set_option maxHeartbeats 560000 in
theorem principal_edges (h : Source R F) (he : F.Exact)
    (hs : (∀ a, GI.Tasks.Label.Step (q.typeLabel F a) R.taskLabel) ∧
      GI.Tasks.Label.Step (q.preliminaryLabel F) R.taskLabel) :
    q.LinearEdges F hu ha A R where
  compare a := by
    apply Edge.expansion (hs.1 a) (by intro hh; cases hh)
      ((q.type_log F hu ha a).trans h.order) ((q.compare_log F hu ha he a).trans h.top)
    apply h.principal (q.multiplicity_pos F ha a) le_rfl (q.supported_site F hu ha a) _
      (.inl (q.linear_cover F hu ha))
    rw [q.compare_mass]
    exact q.vector_budget F hu ha a
  probe a := by
    have ho := (q.probe_log F hu ha a).le.trans (Nat.zero_le R.topLog)
    apply Edge.expansion (hs.1 a) (by intro hh; cases hh)
      ((q.type_log F hu ha a).trans h.order) ho
    apply h.principal (q.multiplicity_pos F ha a) le_rfl (q.supported_site F hu ha a) _
      (.inl (q.linear_cover F hu ha))
    rw [q.probe_mass]
    exact q.vector_budget F hu ha a
  preliminary := by
    refine Edge.expansion ?_ (by intro hh; cases hh) ?_ ?_ ?_
    · change GI.Tasks.Label.Step (q.preliminaryLabel F) R.taskLabel
      exact hs.2
    · exact (q.preliminary_local F hu ha).trans h.order
    · exact (q.top_size F he).trans h.top
    apply h.principal (q.multiplicity_pos F ha (q.baseType F)) le_rfl le_rfl _
      (.inr (q.supported_preliminary F hu ha))
    rw [q.preliminary_mass]
    exact q.supported_budget F hu ha _

end GI.Faithful.Ordinary.Elementary.Task
