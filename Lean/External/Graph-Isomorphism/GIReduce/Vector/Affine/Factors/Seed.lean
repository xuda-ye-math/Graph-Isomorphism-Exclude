module

public import GIReduce.Vector.Affine.Search.Run
public import GITheory.Table.Fixed.Component
public import GITheory.Group.Services.Subnormal

@[expose] public section

/-!
# A lifted factor of the visible chief section

The factor seed construction for fixed tables only needs a
faithful permutation domain. Here it runs on the original cover
without imposing a composition bound on that cover.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport Service ChiefStep Subgroup Tables.Fixed

universe v
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,v} p P d} {x : Job N} (w : x.Seed)

abbrev B := w.lower.group
abbrev U := w.upper.group
abbrev S := sectionGroup w.B w.U

instance sectionNormal : w.S.Normal := section_normal
instance sectionPerfect : Group.IsPerfect w.S := w.perfect
instance sectionNontrivial : Nontrivial w.S := w.lower.section_nontrivial w.upper w.chief.strict

theorem nonabelian : ¬ IsMulCommutative w.S := Group.IsPerfect.not_isMulCommutative _

abbrev project : w.U →* w.S := (QuotientGroup.mk' w.B).subgroupMap w.U

theorem onto : Function.Surjective w.project :=
  (QuotientGroup.mk' w.B).subgroupMap_surjective w.U

theorem projection_ker : w.project.ker = w.B.subgroupOf w.U := by
  rw [project,Subgroup.ker_subgroupMap,QuotientGroup.ker_mk']

def upperList : List w.U := asMembers w.U w.upper.gens w.upper.generated

theorem upperList_eq : listGroup w.upperList = ⊤ := asMembers_generated _ _ _

def relations : List w.U :=
  (asMembers w.B w.lower.gens w.lower.generated).map (inclusion w.chief.strict.le)

theorem kernel_generated : listGroup w.relations = w.project.ker := by
  rw [relations,listGroup_map,asMembers_generated,Subgroup.map_top,inclusion_range,
    w.projection_ker]

theorem short_relations : w.relations.length ≤ Fintype.card P ^ 2 := by
  simpa only [relations,asMembers,List.length_map,List.length_attach] using w.lower.short

abbrev elem : w.U := ⟨w.seed,w.inside⟩
abbrev point := w.project w.elem

theorem nontrivial : w.point ≠ 1 := fun e => w.atom.1 (congrArg Subtype.val e)

theorem spans : Component.Spans w.point := by
  intro K hk hv
  have h := w.chief.section_minimal.inf_eq_bot_or_le (N := K)
  exact h.resolve_left fun he => w.nontrivial (Subtype.ext
    (mem_bot.mp (show w.point.val ∈ (⊥ : Subgroup (N.G ⧸ w.B)) from
      he ▸ (show w.point.val ∈ w.S ⊓ K from ⟨w.point.property,hv⟩))))

def K := normalClosure {g | g ∈ w.elem :: w.relations}

instance : w.K.Normal := by unfold K; infer_instance

def gens [DecidableEq P] : List w.U :=
  (N.domain.restrict w.U).normal w.upperList (w.elem :: w.relations)

theorem generated [DecidableEq P] : listGroup w.gens = w.K :=
  (N.domain.restrict w.U).normal_eq w.upperList_eq _

theorem short [DecidableEq P] : w.gens.length ≤ Fintype.card P ^ 2 :=
  (N.domain.restrict w.U).normal_bound _ _

theorem above : w.project.ker ≤ w.K := by
  rw [← w.kernel_generated,listGroup,closure_le]
  exact fun _ hg => subset_normalClosure (List.mem_cons_of_mem _ hg)

def T := w.K.map w.project

instance : w.T.Normal := (inferInstance : w.K.Normal).map _ w.onto

theorem insideT : w.point ∈ w.T :=
  mem_map_of_mem _ (subset_normalClosure List.mem_cons_self)

theorem pull : w.T.comap w.project = w.K := comap_map_eq_self w.above

theorem least (A : Subgroup w.S) [A.Normal] (ha : w.point ∈ A) : w.T ≤ A := by
  apply map_le_iff_le_comap.mpr
  apply normalClosure_le_normal
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact ha
  · exact w.project.ker_le_comap _ (w.kernel_generated ▸ subset_closure hg)

theorem props : IsSimpleGroup w.T ∧ Group.IsPerfect w.T := by
  have h : SimpleAt w.point.val := w.atom
  obtain ⟨_,A,hs,ha,hv⟩ := h.down
  obtain ⟨hn,hp⟩ := Component.direct w.point w.nontrivial w.spans hs hv
  have he : w.T = A := (Subgroup.isSimpleGroup_iff.mp ha).2 w.T (w.least A hv)
    ((inferInstance : w.T.Normal).subgroupOf _) |>.resolve_left fun he =>
      w.nontrivial (mem_bot.mp (he ▸ w.insideT))
  rw [he]
  exact ⟨ha,hp⟩

instance : IsSimpleGroup w.T := w.props.1

instance : Group.IsPerfect w.T := w.props.2

theorem minimal : MinimalNormal w.T :=
  let h := Subgroup.isSimpleGroup_iff.mp (inferInstance : IsSimpleGroup w.T)
  ⟨h.1,fun K hk hle => h.2 K hle (hk.subgroupOf _)⟩

end GI.Vector.Affine.Job.Seed
