module

public import GIReduce.Abelian.Types.Ordinary.Quartic.Principal
public import GIReduce.Abelian.Types.CopiedLayout
public import GIReduce.Abelian.Types.DirectMap
public import GITheory.Abelian.Types.Class

@[expose] public section

/-!
# Ordinary frame data on the principal chart

All top points occupy one slot. The other slots are the copies of the
supporting sites. Their sizes are bounded by the actual multiplicity of
the type and the inherited maximum width of an ordinary slot.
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

variable (b : Tables.Answer (q.Γ F))

theorem principal_view :
    (q.principalDirect F hu ha he b).view.ρ.toPerm = (q.PrincipalCover F hu ha).subtype :=
  RightAction.toPerm_ofPerm _

theorem principal_read (z : (q.orbitProjection F).synchronized q.leaf.frame.action) :
    (q.principalDirect F hu ha he b).top ((q.principalChart F hu ha).map.rangeRestrict z) =
    (q.orbitProjection F).outer q.leaf.frame.action z :=
  direct_read _ _ _ _ _ _ _ _ _

def principalLayout : (q.principalDirect F hu ha he b).Layout :=
  (q.typeScan F hu ha).layout (q.typeList F) (q.typeList_nodup F) (q.typeList_full F)
    (q.orbitProjection F) (semisimple_normal q.leaf.simple _) (q.top F).range.subtype _
    (q.principal_view F hu ha he b) (q.principal_read F hu ha he b)

theorem principal_bounded : (q.principalLayout F hu ha he b).Bounded
    (q.multiplicity F ha (q.baseType F) * F.slotWidth) F.degree := by
  apply (q.typeScan F hu ha).layout_bounded (q.typeList F) (q.typeList_nodup F)
    (q.typeList_full F) (q.orbitProjection F) (semisimple_normal q.leaf.simple _)
    (q.top F).range.subtype (q.principalDirect F hu ha he b)
    (q.principal_view F hu ha he b) (q.principal_read F hu ha he b)
  intro i
  exact (q.supported_site F hu ha i).trans_eq (congrArg (· * F.slotWidth)
    (q.multiplicity_eq F ha i))

theorem principal_linked (hb : q.ProbeGood F hu ha b) :
    (q.principalLayout F hu ha he b).Linked (q.principal_direct_valid F hu ha he b hb) :=
  (q.typeScan F hu ha).layout_linked (q.typeList F) (q.typeList_nodup F) (q.typeList_full F)
    (q.orbitProjection F) (semisimple_normal q.leaf.simple _) (q.top F).range.subtype
    (q.principalDirect F hu ha he b)
    (q.principal_view F hu ha he b) (q.principal_read F hu ha he b)
    (fun z => chartDenote_apply _ _ _ z) (q.principal_direct_valid F hu ha he b hb)

theorem principal_top_width : F.degree ≤ (q.principalChart F hu ha).width := by
  rw [q.principal_width]
  exact Nat.le_add_right _ _

include he in
theorem principal_class :
    GammaHat d ((q.orbitProjection F).enlarged q.leaf.frame.action) :=
  (q.orbitProjection F).enlarged_class q.leaf.frame.action (q.top_class F he)
    q.leaf.frame.bounded

def principalGenerators : List (q.PrincipalCover F hu ha) :=
  ((q.orbitProjection F).generators q.leaf.frame.action (q.typeList F)
    q.leaf.frame.gens (asMembers (q.Γ F) (q.gamma F) rfl)).map
      (q.principalChart F hu ha).map.rangeRestrict

theorem principal_generated : listGroup (q.principalGenerators F hu ha) = ⊤ := by
  rw [principalGenerators,listGroup_map,(q.orbitProjection F).generated _ _ _ _
    (q.typeList_full F) q.leaf.frame.generated (asMembers_generated _ _ _),Subgroup.map_top]
  exact MonoidHom.range_eq_top.mpr (q.principalChart F hu ha).map.rangeRestrict_surjective

theorem principal_generators_length :
    (q.principalGenerators F hu ha).length =
      q.leaf.frame.gens.length + (q.typeList F).length * (q.gamma F).length := by
  rw [principalGenerators,List.length_map,Projection.generators_length,asMembers,List.length_map,
    List.length_attach]

end GI.Faithful.Ordinary.Elementary.Task
