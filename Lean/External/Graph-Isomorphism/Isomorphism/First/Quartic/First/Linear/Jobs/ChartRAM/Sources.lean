module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Masks
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Prepare

@[expose] public section

/-!
# The two actual mask implementations

Both ports use the original chart's numbered permutation action. The
synchronized and the orbit coordinates have different definitions,
but their root lists are the images of the same single-row units.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Abelian.Preliminary
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}


open GI.Abelian.Types GI.Abelian.Types.Masking GI.FiniteAlgebra.Transport
open GI.Vector.Affine.Frame.Types

structure Query.Source (q : Query) : Prop extends q.MaskSpec where
  generated : listGroup q.B = ⊤
  faithful : Function.Injective q.top

private theorem mask_spec (q : Query) {G : Type} [Group G] (s : List G)
    (place : (q.I → G) →* q.H) (ho : q.C.view.points = List.finRange q.n)
    (hc : q.copies = s.length)
    (hr : q.C.roots = (units q.C.rows s).map place)
    (h : q.C.clip = clip q.C.view.ρ (List.finRange q.n) place q.C.rows s) : q.MaskSpec where
  order := ho
  roots := by rw [hr,List.length_map,units_length,hc]
  clip b x := by rw [h,clip,ho,mask_pairs,Query.masks,hc,hr]

set_option maxHeartbeats 300000 in
theorem principal_source (L : First R t hd k) (b : L.Saved) (y : L.Chart) :
    (principalQuery L b y).Source := by
  let q := L.task
  let F := L.frame
  let u := L.equation.source.inside
  let a := L.equation.live
  let s := asMembers (q.Γ F) (q.gamma F) rfl
  let place := (q.principalChart F u a).map.rangeRestrict.comp
    ((q.orbitProjection F).separately q.leaf.frame.action)
  refine ⟨mask_spec (principalQuery L b y) s place ?_ ?_ ?_ ?_,q.principal_generated F u a,(q.top F).range.subtype_injective⟩
  · rfl
  · simp only [s,asMembers,List.length_map,List.length_attach]
    rfl
  · dsimp only [principalQuery,Query.ofChart,Task.principalDirect,directChart,directRoots]
    simp only [Projection.patchesOf,units,List.map_flatMap,List.map_map]
    rfl
  · dsimp only [principalQuery,Query.ofChart,Task.principalDirect,directChart,Projection.clip,Masking.restrict]
    rfl


open GI.Faithful.Layer

set_option maxHeartbeats 800000 in
private theorem orbit_mask {d k : ℕ} {hd : 5 ≤ d} {j : Internal d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j) (w : q.leaf.job.Seed)
    (L : (q.orbitPresentation F w).Layout) (T : List (q.OrbitCover F w))
    (n : ℕ) (r : GI.Abelian.Preliminary.Request (q.OrbitCover F w)) :
    (Query.ofChart (q.orbitPresentation F w) L T (q.top F).range.subtype n
      (q.gamma F).length r).MaskSpec := by
  let s := asMembers (q.Γ F) (q.gamma F) rfl
  let place := (q.orbitAction F w).rangeRestrict.comp (q.orbitRows F w).separately
  refine mask_spec (Query.ofChart (q.orbitPresentation F w) L T (q.top F).range.subtype n
      (q.gamma F).length r) s place rfl ?_ ?_ ?_
  · simp only [s,asMembers,List.length_map,List.length_attach]
    rfl
  · dsimp only [Query.ofChart,Task.orbitPresentation,Task.orbitRoots]
    simp only [Projection.Rows.insertAll,units,List.map_flatMap,List.map_map]
    rfl
  · dsimp only [Query.ofChart,Task.orbitPresentation,Task.orbitClip,Masking.restrict,
      Task.OrbitCover,Task.orbitDegree,Task.OrbitRows,place,s,Task.orbitRows]
    rfl

theorem orbit_source (z : Orbit.Job R t e hd k) : (orbitQuery z).Source :=
  ⟨orbit_mask z.data.task z.data.frame z.data.seed (z.data.task.orbitLayout z.data.frame z.data.seed)
    z.data.input.gens j.measure z.data.request,z.data.input.generated,
    (z.data.task.top z.data.frame).range.subtype_injective⟩

end GI.Quartic.Large.Linear.Jobs.ChartRAM
