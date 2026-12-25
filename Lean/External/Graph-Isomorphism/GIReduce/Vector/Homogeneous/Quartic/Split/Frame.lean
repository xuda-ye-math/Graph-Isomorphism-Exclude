module

public import GIReduce.Vector.Homogeneous.Quartic.Split.Cover
public import GIReduce.Abelian.Types.Ordinary.Quartic.Bounds

@[expose] public section

/-!
# Restricting a block without enlarging the permutation domain

Use the actual stabilizer of each block on the original cover. Perform
two Schreier passes, one on all generators and one on the old top kernel.
Project the old spanning rows and restrict their probes.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Relative

open GI.FiniteAlgebra GI.Abelian GI.FiniteAlgebra.Transport GI.Vector.Homogeneous.Split
open Module

variable {p d n u w t : ℕ} [Fact p.Prime] {P I : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (A : Relative N u w t) (S : System A.linear A.top.ker I)

variable (i : I)

theorem cover_stable : GI.Vector.Affine.StableOn N.action (A.fix S i) (S.W i) := by
  intro g hg x hx
  rw [← A.acts]
  exact S.stable i (A.denote g) hg x hx

abbrev restricted := Types.restrict (A.cover_stable S i)

theorem joint_action (g : A.fix S i) (v : S.W i) :
    (S.localLinear A.topProjection i).act (A.jointCover S i g) v = (A.restricted S i).act g v := by
  rw [jointCover, MonoidHom.comp_apply,S.localLinear_send]
  exact Subtype.ext (A.acts g.val v.val)

theorem restricted_class : GammaHat d (A.restricted S i).left.range := by
  let f := N.action.left.comp (A.fix S i).subtype
  have hf : f.range ≤ N.action.left.range := by
    rintro _ ⟨g,rfl⟩
    exact ⟨g.val,rfl⟩
  apply GI.Vector.Affine.bounded_image f _ (GammaHat.of_injective (Subgroup.inclusion hf)
    (Subgroup.inclusion_injective _) N.bounded)
  intro g hg
  exact ((A.restricted S i).left_eq_one g).mpr fun x =>
    Subtype.ext ((N.action.left_eq_one g.val).mp hg x.val)

def blockCoords : Coordinates (ZMod p) (S.W i) where
  gens := N.coords.gens.map (S.column i)
  tests := N.coords.tests.map fun c => c.comp (S.W i).subtype
  spans := by
    rw [Coordinates.rowSpan_image,N.coords.spans,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (fun w => ⟨w.val,S.column_fixed i w⟩)
  separates v hv := Subtype.ext
    (N.coords.separates v.val fun c hc => hv _ (List.mem_map.mpr ⟨c,hc,rfl⟩))

variable [Fintype I] [DecidableEq I] [DecidableEq P]

def blockRows (xs : List N.G) :=
  N.domain.reduce (Sift.stabilizerList (A.onBlocks S) i xs)

theorem blockRows_generates :
    listGroup (A.blockRows S i N.gens) = A.fix S i := by
  rw [blockRows,N.domain.reduce_eq,Sift.stabilizerList_correct,N.generated,top_inf_eq]

def blockGenerators :=
  asMembers _ (A.blockRows S i N.gens) (A.blockRows_generates S i)

theorem blockGenerators_short : (A.blockGenerators S i).length ≤ Fintype.card P ^ 2 := by
  rw [blockGenerators,asMembers,List.length_map,List.length_attach]
  exact N.domain.reduce_bound _

theorem blockRows_roots :
    listGroup (A.blockRows S i A.roots) = A.output.ker ⊓ A.fix S i := by
  rw [blockRows,N.domain.reduce_eq,Sift.stabilizerList_correct,A.kernel]

def blockRoots : List (A.fix S i) :=
  (asMembers _ (A.blockRows S i A.roots) (A.blockRows_roots S i)).map (Subgroup.inclusion inf_le_right)

theorem blockRoots_short : (A.blockRoots S i).length ≤ Fintype.card P ^ 2 := by
  rw [blockRoots,List.length_map,asMembers,List.length_map,List.length_attach]
  exact N.domain.reduce_bound _

theorem blockRoots_exact : listGroup (A.blockRoots S i) = (A.blockTop S i).ker := by
  rw [blockRoots,listGroup_map,asMembers_generated,Subgroup.map_top]
  ext g
  rw [MonoidHom.mem_range,MonoidHom.mem_ker]
  exact ⟨by rintro ⟨x,rfl⟩; exact x.property.1,fun hg => ⟨⟨g.val,hg,g.property⟩,Subtype.ext rfl⟩⟩

def blockFrame : GI.Vector.Affine.Frame.{0,0} p P d where
  G := A.fix S i
  V := S.W i
  π := N.π.comap (A.fix S i).subtype
  faithful := fun _ _ he => Subtype.ext (N.faithful he)
  points := N.points
  full := N.full
  gens := A.blockGenerators S i
  generated := asMembers_generated _ _ _
  action := A.restricted S i
  coords := A.blockCoords S i
  bounded := A.restricted_class S i

theorem blockFrame_width : (A.blockFrame S i).width = N.width := by
  change max (A.blockCoords S i).gens.length (A.blockCoords S i).tests.length = _
  simp only [blockCoords,List.length_map]
  rfl

theorem blockFrame_bounds (h : N.Bounds n) : (A.blockFrame S i).Bounds n := by
  refine ⟨h.large,h.characteristic,h.degree,?_,h.points,?_⟩
  · rw [blockFrame_width]
    exact h.width
  exact (A.blockGenerators_short S i).trans
    ((Nat.pow_le_pow_left h.degree 2).trans_eq (pow_mul _ 6 2).symm)

end GI.Vector.Homogeneous.Relative
