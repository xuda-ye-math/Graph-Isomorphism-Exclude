module

public import GIReduce.Abelian.Types.PrincipalClip
public import GIReduce.Abelian.Types.Frame
public import GIReduce.Bound.Ordinary.Nonprincipal.Table
public import GIReduce.Bound.Ordinary.Elementary.Points
public import GITheory.Abelian.Types.PrincipalMoves

@[expose] public section
set_option Elab.async false
set_option backward.proofsInPublic true

/-!
# Numbered principal charts on an actual elementary equation

The component list comes from the Frobenius split of the kernel
centralizer. The copied points are computed by the support test on
the effective local rows of the elementary source.
-/

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open GI.Vector.Affine.Frame.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)
    (hu : U.group ≤ F.kernel) (ha : ¬ q.topOnly F) (he : F.Exact)

open GI.Abelian.Preliminary GI.FiniteAlgebra.Transport

def typeList := roster q.leaf.frame (q.gamma F) q.leaf.simple q.leaf.positive

theorem typeList_nodup : (q.typeList F).Nodup :=
  distinct q.leaf.frame (q.gamma F) q.leaf.simple q.leaf.positive

theorem typeList_full (a : q.Label F) : a ∈ q.typeList F :=
  roster_full q.leaf.frame (q.gamma F) q.leaf.simple q.leaf.positive a

theorem type_count : (q.typeList F).length = Nat.card (q.Label F) :=
  (count q.leaf.frame (q.gamma F) q.leaf.simple q.leaf.positive).symm

abbrev typeFintype : Fintype (q.Label F) :=
  labelType q.leaf.frame (q.gamma F) q.leaf.simple q.leaf.positive

def typeScan : (q.localPoints F hu ha).Scan :=
  (q.localPoints F hu ha).scan (semisimple_normal q.leaf.simple _)
    q.entry.frame.coords q.leaf.frame.coords (q.rows F ha)
    (List.finRange j.degree) List.mem_finRange (List.nodup_finRange _)

def principalChart : (q.orbitProjection F).Chart q.leaf.frame.action := by
  let _ := labelEq q.leaf.frame (q.gamma F)
  exact (q.typeScan F hu ha).chart (q.typeList F) (q.typeList_nodup F) (q.typeList_full F)
    (q.orbitProjection F) (semisimple_normal q.leaf.simple _)
    (q.top F).range.subtype (q.top F).range.subtype_injective

theorem principal_width :
    (q.principalChart F hu ha).width = F.degree + Nat.card (q.localPoints F hu ha).Carrier := by
  let _ := labelEq q.leaf.frame (q.gamma F)
  exact (q.typeScan F hu ha).chart_width (q.typeList F) (q.typeList_nodup F) (q.typeList_full F)
    (q.orbitProjection F) (semisimple_normal q.leaf.simple _)
    (q.top F).range.subtype (q.top F).range.subtype_injective

abbrev PrincipalCover := (q.principalChart F hu ha).map.range

abbrev PrincipalRequest := GI.Abelian.Preliminary.Request (q.PrincipalCover F hu ha)

noncomputable def principalInterpret :=
  let _ := q.typeFintype F
  chartDenote ((q.orbitProjection F).denote q.leaf.frame.action)
    (q.principalChart F hu ha).map (q.principalChart F hu ha).kernel

def principalClip := by
  let _ := labelEq q.leaf.frame (q.gamma F)
  exact (q.orbitProjection F).clip q.leaf.frame.action (q.principalChart F hu ha)
    (q.typeList F) (asMembers (q.Γ F) (q.gamma F) rfl)

theorem principal_clips :
    Clips (q.principalInterpret F hu ha) ((q.orbitProjection F).top q.leaf.frame.action)
      ((q.orbitProjection F).kernelProduct q.leaf.frame.action) (q.principalClip F hu ha) := by
  let _ := labelEq q.leaf.frame (q.gamma F)
  let _ := q.typeFintype F
  exact (q.orbitProjection F).clips _ _ _ _ (q.typeList_full F) (asMembers_generated _ _ _)

theorem principal_moves :
    Moves ((q.orbitProjection F).top q.leaf.frame.action)
      ((q.orbitProjection F).kernelProduct q.leaf.frame.action) :=
  (q.orbitProjection F).moves _

end GI.Faithful.Ordinary.Elementary.Task
