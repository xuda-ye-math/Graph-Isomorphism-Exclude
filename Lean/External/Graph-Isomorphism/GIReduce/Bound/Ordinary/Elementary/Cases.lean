module

public import GIReduce.Bound.Ordinary.Elementary.Request

@[expose] public section

/-!
# Exact hypotheses available at the three residual cases

Every retained equation descends to the faithful linear image, and
hence through the first coordinate modulo the upper denominator.
A top request has large order in its own right. A principal request
has two nonzero vectors. A nonprincipal request supplies a perfect
normal subgroup inside the active local image.
-/

namespace GI.Faithful.Ordinary.Elementary

open GI.Faithful.Layer GI.Vector.Affine GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)

namespace Task

theorem first_silent (z : q.leaf.job.Shape) :
    Silent q.leaf.frame.action q.leaf.job.f q.upper.ker :=
  z.silent_of_kills q.leaf.simple fun _ hg =>
    (q.leaf.frame.action.left_eq_one _).mp (q.linear_kernel hg)

theorem first_large (h : q.leaf.job.WideOrbit (cap j hd)) (z : q.leaf.job.Shape) :
    cap j hd < Nat.card q.upper.range :=
  h.large_image _ (q.first_silent z)

theorem local_active (h : ¬ q.topOnly F) :
    q.localImage F ≠ ⊥ ∧ ¬ Kills q.leaf.frame.action (listGroup (q.gamma F)) := by
  rw [q.gamma_generated]
  exact ⟨fun he => h ((q.trivial_iff F).mpr he),fun he => h ((q.topOnly_iff F).mpr he)⟩

theorem top_input (t : q.leaf.job.Through (q.top F)) (h : q.leaf.job.WideOrbit (cap j hd)) :
    t.frame.Bounds (j.single hd).measure ∧ t.frame.action.Simple ∧
    t.frame.bits = q.leaf.frame.bits ∧ cap j hd < Nat.card (q.top F).range := by
  refine ⟨t.size q.leaf.size ?_,t.simple q.leaf.simple,rfl,h.large_image _ t.silent⟩
  apply le_trans F.degree_le
  have he := (j.single hd).degree_le
  change j.degree + 1 + 2 ≤ (j.single hd).measure at he
  exact (by omega : j.degree ≤ (j.single hd).measure).trans (Nat.le_self_pow (by decide) _)

theorem linear_request (h : q.leaf.job.WideOrbit (cap j hd)) (a : q.leaf.frame.V)
    (ha : q.leaf.job.origin = some a) :
    a ≠ 0 ∧ q.leaf.job.target + a ≠ 0 ∧
    q.leaf.job.solutions =
      {g | q.leaf.frame.action.act g a = q.leaf.job.target + a} :=
  ⟨(h.moving cap_pos a ha).1,(h.moving cap_pos a ha).2,q.leaf.job.linear_fiber ha⟩

theorem perfect_request (w : q.leaf.job.Seed)
    (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f) (ha : ¬ q.topOnly F) :
    w.core ≤ q.localImage F ∧ Group.IsPerfect w.core ∧ MinimalNormal w.core ∧
    (∀ (K : Subgroup q.leaf.frame.action.left.range) [K.Normal], MinimalNormal K → K = w.core) ∧
    Silent q.leaf.frame.action q.leaf.job.f q.leaf.frame.action.left.ker :=
  ⟨q.local_core F w hn ha,inferInstance,w.minimal_core q.leaf.simple hn,
    fun K _ h => w.unique_core q.leaf.simple hn K h,w.linear_silent q.leaf.simple⟩

end Task
end GI.Faithful.Ordinary.Elementary
