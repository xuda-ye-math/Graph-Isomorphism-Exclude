module

public import GIReduce.Table.Fixed.Joint.Section
public import GITheory.Table.Fixed.Component
public import GITheory.Group.Services.Subnormal

@[expose] public section

/-!
# A simple direct factor from one lifted element

The chosen element is nontrivial in the section and belongs to some
simple subnormal subgroup. Its normal closure under the upper group,
together with the lower generators, gives that entire factor upstairs.
-/

namespace GI.Tables.Fixed.Joint.Section

open GI.ChiefStep GI.Faithful

variable {H : Type} [Group H] {s d : ℕ} (x : Section d s H)

abbrev S := sectionGroup x.B x.U

abbrev project : x.U →* x.S := (QuotientGroup.mk' x.B).subgroupMap x.U

theorem onto : Function.Surjective x.project :=
  (QuotientGroup.mk' x.B).subgroupMap_surjective x.U

theorem projection_ker : x.project.ker = x.B.subgroupOf x.U := by
  rw [project,Subgroup.ker_subgroupMap,QuotientGroup.ker_mk']

def upperBase : Numbered d s x.U where
  action := x.base.action.comp x.U.subtype
  injective := x.base.injective.comp x.U.subtype_injective
  gens := inside x.U x.factor.upper x.factor.high
  generated := inside_generates _ _ _
  classBound := x.base.classBound.subgroup _

def relations : List x.U :=
  (inside x.B x.factor.lower x.factor.low).map (Subgroup.inclusion x.factor.chief.strict.le)

theorem kernel_generated : listGroup x.relations = x.project.ker := by
  rw [relations,listGroup_map,inside_generates,Subgroup.map_top,Subgroup.inclusion_range,
    x.projection_ker]

theorem short_upper : x.upperBase.gens.length ≤ s ^ 2 := by
  simp only [upperBase,inside,List.length_map,List.length_attach]
  exact x.factor.upper_length

theorem short_relations : x.relations.length ≤ s ^ 2 := by
  rw [relations,List.length_map,inside,List.length_map,List.length_attach]
  exact x.factor.lower_length

abbrev permutation := RightAction.ofPerm x.upperBase.action

theorem faithful : Function.Injective x.permutation.toPerm := by
  rw [permutation,RightAction.toPerm_ofPerm]
  exact x.upperBase.injective

theorem perfect_section : Group.IsPerfect x.S := by
  have : Finite H := Finite.of_injective x.base.action x.base.injective
  have hn := section_normal (B := x.B) (U := x.U)
  exact x.factor.chief.section_minimal.perfect_subnormal x.nonabelian hn.isSubnormal le_rfl

structure Seed where
  g : x.U
  nontrivial : x.project g ≠ 1
  simple : ∃ A : Subgroup x.S, A.IsSubnormal ∧ IsSimpleGroup A ∧ x.project g ∈ A

namespace Seed

variable {x} (w : x.Seed)

abbrev v := x.project w.g

theorem spans : Component.Spans w.v := by
  have hn := section_normal (B := x.B) (U := x.U)
  intro K hk hv
  have h := x.factor.chief.section_minimal.inf_eq_bot_or_le (N := K)
  exact h.resolve_left fun he => w.nontrivial (Subtype.ext
    (Subgroup.mem_bot.mp (show w.v.val ∈ (⊥ : Subgroup (H ⧸ x.B)) from
      he ▸ (show w.v.val ∈ x.S ⊓ K from ⟨w.v.property,hv⟩))))

def K := Subgroup.normalClosure {g | g ∈ w.g :: x.relations}

instance : w.K.Normal := by unfold K; infer_instance

def gens : List x.U :=
  letI := x.upperBase.injective.decidableEq
  NormalList.compute x.permutation (List.finRange s) x.upperBase.gens (w.g :: x.relations)

theorem generated : listGroup w.gens = w.K :=
  let := x.upperBase.injective.decidableEq
  NormalList.correct _ _ _ _ x.faithful List.mem_finRange x.upperBase.generated

theorem short : w.gens.length ≤ s ^ 2 := by
  let := x.upperBase.injective.decidableEq
  have h := NormalList.length_le x.permutation (List.finRange s) x.upperBase.gens (w.g :: x.relations)
    x.faithful List.mem_finRange (Fintype.card (Fin s) * Fintype.card (Fin s))
  simpa only [gens,NormalList.compute,Nat.card_fin,Nat.pow_two] using h

theorem above : x.project.ker ≤ w.K := by
  rw [← x.kernel_generated,listGroup,Subgroup.closure_le]
  exact fun _ hg => Subgroup.subset_normalClosure (List.mem_cons_of_mem _ hg)

def T := w.K.map x.project

instance : w.T.Normal := (inferInstance : w.K.Normal).map _ x.onto

theorem inside : w.v ∈ w.T :=
  Subgroup.mem_map_of_mem _ (Subgroup.subset_normalClosure List.mem_cons_self)

theorem pull : w.T.comap x.project = w.K := Subgroup.comap_map_eq_self w.above

theorem least (A : Subgroup x.S) [A.Normal] (ha : w.v ∈ A) : w.T ≤ A := by
  apply Subgroup.map_le_iff_le_comap.mpr
  apply Subgroup.normalClosure_le_normal
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact ha
  · exact x.project.ker_le_comap _ (x.kernel_generated ▸ Subgroup.subset_closure hg)

theorem props : IsSimpleGroup w.T ∧ Group.IsPerfect w.T := by
  have : Finite H := Finite.of_injective x.base.action x.base.injective
  have := x.perfect_section
  obtain ⟨A,hs,ha,hv⟩ := w.simple
  obtain ⟨hn,hp⟩ := Component.direct w.v w.nontrivial w.spans hs hv
  have he : w.T = A := (Subgroup.isSimpleGroup_iff.mp ha).2 w.T (w.least A hv)
    ((inferInstance : w.T.Normal).subgroupOf _) |>.resolve_left fun he =>
      w.nontrivial (Subgroup.mem_bot.mp (he ▸ w.inside))
  rw [he]
  exact ⟨ha,hp⟩

instance : IsSimpleGroup w.T := w.props.1

instance : Group.IsPerfect w.T := w.props.2

theorem minimal : MinimalNormal w.T :=
  let h := Subgroup.isSimpleGroup_iff.mp (inferInstance : IsSimpleGroup w.T)
  ⟨h.1,fun K hk hle => h.2 K hle (hk.subgroupOf _)⟩

end Seed

end GI.Tables.Fixed.Joint.Section
