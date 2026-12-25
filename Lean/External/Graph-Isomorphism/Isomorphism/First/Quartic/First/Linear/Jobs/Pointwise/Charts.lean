module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Copied
public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Wreath
public import GIReduce.Abelian.Types.Ordinary.Quartic.PrincipalLayout
public import GIReduce.Abelian.Types.Ordinary.Quartic.OrbitGeometry

@[expose] public section

/-!
# Actual masks for the two preliminary charts

The independent kernel generators in the principal case act on
copied sites. The nonprincipal construction has a numbered wreath
action instead. Both implement the same pointwise clipping rule.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open GI.Vector.Affine.Frame.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)
    (hu : U.group ≤ F.kernel) (ha : ¬ q.topOnly F) (he : F.Exact)

open GI.Bound GI.Abelian.Preliminary GI.FiniteAlgebra.Transport

attribute [local instance] typeFintype typeDecidable

set_option maxHeartbeats 1800000 in
theorem principal_masked (b : Tables.Answer (q.Γ F)) :
    (q.principalLayout F hu ha he b).Masked :=
  (q.typeScan F hu ha).layout_masked (q.typeList F) (q.typeList_nodup F) (q.typeList_full F)
    (q.orbitProjection F) (semisimple_normal q.leaf.simple _) (q.top F).range.subtype
    (q.principalDirect F hu ha he b)
    (q.principal_view F hu ha he b) (q.principal_read F hu ha he b)
    (asMembers (q.Γ F) (q.gamma F) rfl) (asMembers_generated _ _ _) rfl

set_option maxHeartbeats 1800000 in
theorem orbit_masked (w : q.leaf.job.Seed) : (q.orbitLayout F w).Masked := by
  let S := q.orbitRows F w
  refine Masking.masked S.separately (q.orbitAction F w) (List.finRange _)
    (asMembers (q.Γ F) (q.gamma F) rfl) (q.orbitPresentation F w) (q.orbitLayout F w) List.mem_finRange
    (asMembers_generated _ _ _) (q.orbit_view F w) (by rfl) ?_ ?_
  · intro z hz
    apply S.separately_range.ge
    exact (q.orbitRead_apply F w z).symm.trans hz
  · intro f y h
    let s := q.gamma F
    let O := q.orbitBase F w
    let t := q.orbitProjection F
    refine Wreath.chart_fixed_of_entry ((q.top F).range.subtype (S.outer (S.separately f)))
      (w.orbitBlocks s O t (S.separately f)) ?_ ?_ y ?_
    · rw [S.separately_outer,map_one]
    · change (w.orbitTop s t).toPerm (S.outer (S.separately f)) = 1
      rw [S.separately_outer,map_one]
    · intro i hi
      change w.orbitPerm s O (w.orbitRoute s O i (S.atRow (S.separately f) i)) = 1
      rw [S.separately_at,h i hi]
      exact (congrArg (w.orbitPerm s O) (w.orbitRoute_one s O i)).trans (map_one _)

end GI.Faithful.Ordinary.Elementary.Task
