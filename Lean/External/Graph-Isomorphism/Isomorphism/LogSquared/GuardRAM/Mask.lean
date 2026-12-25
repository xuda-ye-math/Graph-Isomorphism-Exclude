module

public import GIReduce.Bound.LogSquared.Active.Layout
public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Charts

@[expose] public section

/-! # Pointwise support for the short marked wreath action -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Active
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

open GI.Abelian.Types GI.Height GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage
variable (ha : ¬ q.task.topOnly F)
    (hi : q.Inside (F.partSlice (some false)) F.leftover) (main : GI.CFSG)

open GI.Abelian.Preliminary GI.Vector.Affine GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable (z : q.task.leaf.job.Seed)
    (hn : ¬ Principal q.task.leaf.frame.action q.task.leaf.job.f)
    (r : Mark q z)


open GI.LogSquared.Affine (Marker)
open GI.Faithful.Layer GI.Vector.Affine.Frame.Types

set_option maxHeartbeats 1700000 in
theorem masked : (layout q z r).Masked := by
  let T := q.task
  let S := T.orbitRows F z
  refine Masking.masked S.separately (shortMap q z r) (List.finRange _)
    (asMembers (T.Γ F) (T.gamma F) rfl) (presentation q z r) (layout q z r) List.mem_finRange
    (asMembers_generated _ _ _) (view q z r) (by rfl) ?_ ?_
  · intro a hz
    apply S.separately_range.ge
    exact (read_apply q z r a).symm.trans hz
  · intro f y h
    let s := T.gamma F
    let O := base q z
    let t := T.orbitProjection F
    refine Wreath.chart_fixed_of_entry ((T.top F).range.subtype (S.outer (S.separately f)))
      (Marker.blocks s O r t (S.separately f)) ?_ ?_ y ?_
    · rw [S.separately_outer,map_one]
    · change (z.orbitTop s t).toPerm (S.outer (S.separately f)) = 1
      rw [S.separately_outer,map_one]
    · intro i hi
      change Marker.localPerm s O r (z.orbitRoute s O i (S.atRow (S.separately f) i)) = 1
      rw [S.separately_at,h i hi]
      exact (congrArg (Marker.localPerm s O r) (z.orbitRoute_one s O i)).trans (map_one _)

end GI.LogSquared.Wide.Active
end
