module

public import GIReduce.Bound.LogSquared.Active.Layout

@[expose] public section

/-!
# Faithfulness on each marked row and the ordinary cut geometry
-/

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

set_option maxHeartbeats 850000 in
theorem pointwise (i : q.task.OrbitRows F z) (x : (presentation q z r).top.ker)
    (h : ∀ y, (layout q z r).owner y = some i →
      (presentation q z r).view.ρ.toPerm x.val y = y) :
    (presentation_valid q z hn r).entry i x = 1 := by
  let s := q.task.gamma F
  let O := base q z
  let t := q.task.orbitProjection F
  let S := z.orbitMatrix s t
  let D := q.task.orbitStructure F z hn
  let u := Direct.toKernel (interpret q z hn r) D.top (presentation q z r).top
    (presentation_valid q z hn r).top
  obtain ⟨a,hz⟩ := (shortMap q z r).rangeRestrict_surjective x.val
  have ht : a ∈ S.outer.ker := by
    change (z.orbitMatrix (q.task.gamma F) (q.task.orbitProjection F)).outer a = 1
    rw [← read_apply q z r,hz]
    exact x.property
  obtain ⟨f,hf⟩ := S.separately_range.ge ht
  subst a
  have he : u x = D.insert f := by
    apply Subtype.ext
    change interpret q z hn r x.val = D.denote (S.separately f)
    rw [← hz]
    exact chartDenote_apply _ _ _ _
  have hm : (Affine.Marker.blocks s O r t (S.separately f)).base i = 1 := by
    apply Wreath.chartOwner_fixed ((q.task.top F).range.subtype (S.outer (S.separately f)))
    intro y hy
    have hh := h y hy
    rw [view,← hz] at hh
    exact hh
  change D.product (u x) i = 1
  rw [he,D.product_insert]
  have h₁ : (z.orbitBlocks s O t (S.separately f)).base i = 1 := by
    let a := z.orbitRoute s O i (S.atRow (S.separately f) i)
    change a ∈ (z.orbitPerm s O).ker
    rw [← Affine.Marker.local_kernel s O r]
    exact hm
  have hk := (z.orbitRoute_kernel s O i q.task.leaf.simple hn (f i)).mp h₁
  change f i ∈ (z.orbitGamma s i).rangeRestrict.ker
  rw [MonoidHom.ker_rangeRestrict]
  exact hk

theorem linked : (layout q z r).Linked (presentation_valid q z hn r) :=
  ⟨pointwise q z hn r,(q.task.orbitStructure F z hn).clip_conjugate
    (presentation_valid q z hn r)⟩

theorem cut :
    let C := presentation q z r
    let D := q.task.orbitStructure F z hn
    C.Cut (interpret q z hn r) D.top D.product C.relations :=
  (presentation_valid q z hn r).cut (K := q.task.OrbitFamily F z)
    (q.task.orbit_moves F z hn) (q.task.orbit_uniform F z hn)

include ha in
theorem geometry : (cut q z hn r).Geometry (layout q z r) :=
  ⟨view q z r,top_width q z r,linked q z hn r,fun i =>
    Finite.one_lt_card_iff_nontrivial.mp (q.task.orbit_nontrivial F z hn ha i)⟩


end GI.LogSquared.Wide.Active
end
