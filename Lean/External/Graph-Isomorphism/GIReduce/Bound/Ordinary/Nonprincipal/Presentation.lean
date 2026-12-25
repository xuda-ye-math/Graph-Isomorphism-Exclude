module

public import GIReduce.Bound.Ordinary.Nonprincipal.Ledger
public import GITheory.Abelian.Preliminary.Charges

@[expose] public section

/-!
# The preliminary permutation domain and its exact interpretation

The synchronized action uses a single chart with a separate block
for the top. Its range is isomorphic to the denoted enlargement. The
input generator list includes the simultaneous generators and the
independent copies of the top kernel. A paired sift reads the top.
-/

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j) (w : q.leaf.job.Seed)
    (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f) (ha : ¬ q.topOnly F)

open GI.Abelian.Preliminary

def orbitAction :=
  w.orbitChart (q.gamma F) (q.orbitBase F w) (q.orbitProjection F) (q.top F).range.subtype

abbrev orbitDegree := w.orbitChartDegree (q.gamma F) (q.orbitBase F w) F.degree

abbrev OrbitCover := (q.orbitAction F w).range

abbrev OrbitQuestion := GI.Abelian.Preliminary.Request (q.OrbitCover F w)

def orbitStructure :=
  w.orbitFactors (q.gamma F) (q.orbitProjection F) q.leaf.simple hn

noncomputable def orbitInterpret : q.OrbitCover F w →* (q.orbitStructure F w hn).Ambient :=
  w.orbitDenote (q.gamma F) (q.orbitBase F w) (q.orbitProjection F) (q.top F).range.subtype
    q.leaf.simple hn (q.top F).range.subtype_injective

theorem orbitInterpret_bijective : Function.Bijective (q.orbitInterpret F w hn) :=
  w.orbitDenote_bijective (q.gamma F) (q.orbitBase F w) (q.orbitProjection F)
    (q.top F).range.subtype (q.top F).range.subtype_injective q.leaf.simple hn

theorem orbitStructure_class (he : F.Exact) : GammaHat d (q.orbitStructure F w hn).Ambient := by
  let D := q.orbitStructure F w hn
  exact GammaHat.extension D.top (GammaHat.of_injective D.product.toMonoidHom D.product.injective
    (GammaHat.pi (A := fun O => ↥(q.OrbitK F w O)) (q.orbit_class F w hn))) (q.top_class F he)

include hn in
theorem orbitCover_class (he : F.Exact) : GammaHat d (q.OrbitCover F w) :=
  GammaHat.of_injective (q.orbitInterpret F w hn) (q.orbitInterpret_bijective F w hn).1
    (q.orbitStructure_class F w hn he)

def orbitChartInput (he : F.Exact) : Numbered d (q.orbitDegree F w) (q.OrbitCover F w) where
  action := (q.OrbitCover F w).subtype
  injective := (q.OrbitCover F w).subtype_injective
  gens := (w.orbitGenerators (q.gamma F) (q.orbitProjection F)).map (q.orbitAction F w).rangeRestrict
  generated := by
    rw [listGroup_map,w.orbitGenerators_eq,Subgroup.map_top]
    exact MonoidHom.range_eq_top.mpr (q.orbitAction F w).rangeRestrict_surjective
  classBound := q.orbitCover_class F w hn he

theorem orbitChartInput_length (he : F.Exact) :
    (q.orbitChartInput F w hn he).gens.length =
      q.leaf.frame.gens.length + (w.orbitLayer (q.gamma F)).count * (q.gamma F).length := by
  rw [orbitChartInput,List.length_map,w.orbitGenerators_length]

def orbitRead : q.OrbitCover F w →* (q.top F).range :=
  ChartAnswer.readTop (q.orbitRows F w).outer (q.orbitAction F w)
    (w.orbitChart_top (q.gamma F) (q.orbitBase F w) (q.orbitProjection F)
      (q.top F).range.subtype (q.top F).range.subtype_injective)
    (w.orbitGenerators (q.gamma F) (q.orbitProjection F))
    (w.orbitGenerators_eq (q.gamma F) (q.orbitProjection F))
    (q.top F).range.subtype (q.top F).range.subtype_injective

theorem orbitRead_eq :
    q.orbitRead F w = (q.orbitStructure F w hn).top.comp (q.orbitInterpret F w hn) :=
  ChartAnswer.top_comp (q.orbitRows F w).outer (q.orbitAction F w) _ _ _ _ _
    (q.orbitStructure F w hn).denote _ (q.orbitStructure F w hn).top rfl

def OrbitDirect (a : q.OrbitQuestion F w) : Prop :=
  a.Normalized (q.orbitInterpret F w hn) (q.orbitStructure F w hn).top
    (q.orbitStructure F w hn).product

end GI.Faithful.Ordinary.Elementary.Task
