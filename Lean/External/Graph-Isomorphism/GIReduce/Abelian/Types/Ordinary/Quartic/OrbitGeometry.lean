module

public import GIReduce.Abelian.Types.Ordinary.Quartic.OrbitLayout
public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Quartic.Frame

@[expose] public section

/-!
# Ordinary frame geometry for the orbit stage

A permutation fixing every point of one row has trivial row image.
Covariance uses the explicit outer action of the orbit matrix.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)
    (w : q.leaf.job.Seed) (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f)
    (ha : ¬ q.topOnly F)

open GI.Bound GI.Abelian.Preliminary GI.FiniteAlgebra.Transport

theorem orbit_chart_pointwise (i : q.OrbitRows F w) (x : (q.orbitPresentation F w).top.ker)
    (h : ∀ y, (q.orbitLayout F w).owner y = some i →
      (q.orbitPresentation F w).view.ρ.toPerm x.val y = y) :
    (q.orbitPresentation_valid F w hn).entry i x = 1 := by
  let s := q.gamma F
  let O := q.orbitBase F w
  let t := q.orbitProjection F
  let S := w.orbitMatrix s t
  let D := q.orbitStructure F w hn
  let u := Direct.toKernel (q.orbitInterpret F w hn) D.top (q.orbitPresentation F w).top
    (q.orbitPresentation_valid F w hn).top
  obtain ⟨z,hz⟩ := (q.orbitAction F w).rangeRestrict_surjective x.val
  have ht : z ∈ S.outer.ker := by
    change (w.orbitMatrix (q.gamma F) (q.orbitProjection F)).outer z = 1
    rw [← q.orbitRead_apply F w,hz]
    exact x.property
  obtain ⟨f,hf⟩ := S.separately_range.ge ht
  subst z
  have he : u x = D.insert f := by
    apply Subtype.ext
    change q.orbitInterpret F w hn x.val = D.denote (S.separately f)
    rw [← hz]
    exact chartDenote_apply _ _ _ _
  have hm : (w.orbitBlocks s O t (S.separately f)).base i = 1 := by
    apply Wreath.chartOwner_fixed ((q.top F).range.subtype (S.outer (S.separately f)))
    intro y hy
    have hh := h y hy
    rw [q.orbit_view,← hz] at hh
    exact hh
  change D.product (u x) i = 1
  rw [he,D.product_insert]
  have hk := (w.orbitRoute_kernel s O i q.leaf.simple hn (f i)).mp hm
  change f i ∈ (w.orbitGamma s i).rangeRestrict.ker
  rw [MonoidHom.ker_rangeRestrict]
  exact hk

theorem orbit_linked :
    (q.orbitLayout F w).Linked (q.orbitPresentation_valid F w hn) :=
  ⟨q.orbit_chart_pointwise F w hn,(q.orbitStructure F w hn).clip_conjugate
    (q.orbitPresentation_valid F w hn)⟩

theorem orbit_cut :
    let C := q.orbitPresentation F w
    let D := q.orbitStructure F w hn
    C.Cut (q.orbitInterpret F w hn) D.top D.product C.relations :=
  (q.orbitPresentation_valid F w hn).cut (K := q.OrbitFamily F w)
    (q.orbit_moves F w hn) (q.orbit_uniform F w hn)

include ha in
theorem orbit_geometry : (q.orbit_cut F w hn).Geometry (q.orbitLayout F w) :=
  ⟨q.orbit_view F w,q.orbit_top_width F w,q.orbit_linked F w hn,fun i =>
    Finite.one_lt_card_iff_nontrivial.mp (q.orbit_nontrivial F w hn ha i)⟩

end GI.Faithful.Ordinary.Elementary.Task
