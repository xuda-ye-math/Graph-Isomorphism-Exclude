module

public import GIReduce.Vector.Affine.Search.Section

@[expose] public section

/-!
# Simple quotient candidates in a permutation cover

Grow a normal series using the atom routine. At a perfect chief step
the normal closure of the returned atom inside the upper endpoint
is one direct factor modulo the lower endpoint. It fills the section
exactly when the section is simple. This tests simplicity without
enumerating normal subgroups or the elements of the section.
-/

namespace GI.Height.Compute

open Service ChiefStep Subgroup Tables.Fixed Vector.Affine.Search

structure Candidate (G : Type) [Group G] (n : ℕ) where
  lower : Node G n
  upper : Node G n
  chief : ChiefStep lower.group upper.group
  perfect : Group.IsPerfect (sectionGroup lower.group upper.group)
  seed : upper.group
  atom : SimpleAt (QuotientGroup.mk' lower.group seed.val)

namespace Candidate

variable {G X : Type} [Group G] {n : ℕ} (x : Candidate G n)

abbrev B := x.lower.group
abbrev U := x.upper.group
abbrev S := sectionGroup x.B x.U

instance sectionNormal : x.S.Normal := section_normal
instance sectionPerfect : Group.IsPerfect x.S := x.perfect
instance sectionNontrivial : Nontrivial x.S :=
  x.S.nontrivial_iff_ne_bot.mpr x.chief.section_minimal.1

abbrev project : x.U →* x.S := (QuotientGroup.mk' x.B).subgroupMap x.U

theorem onto : Function.Surjective x.project :=
  (QuotientGroup.mk' x.B).subgroupMap_surjective x.U

theorem projection_ker : x.project.ker = x.B.subgroupOf x.U := by
  rw [project,Subgroup.ker_subgroupMap,QuotientGroup.ker_mk']

def gens := fullList x.U x.upper.gens x.upper.generated

theorem generated : listGroup x.gens = ⊤ := fullList_eq _ _ _

def low := (fullList x.B x.lower.gens x.lower.generated).map (inclusion x.chief.strict.le)

theorem kernel : listGroup x.low = x.project.ker := by
  rw [low,listGroup_map,fullList_eq,Subgroup.map_top,inclusion_range,x.projection_ker]

theorem short : x.gens.length ≤ n ^ 2 := by
  rw [gens,fullList,liftList_length]
  exact x.upper.short

theorem short_low : x.low.length ≤ n ^ 2 := by
  rw [low,List.length_map,fullList,liftList_length]
  exact x.lower.short

abbrev point := x.project x.seed

theorem nontrivial : x.point ≠ 1 := fun h => x.atom.1 (congrArg Subtype.val h)

theorem spans : Component.Spans x.point := by
  intro K hk hv
  exact (x.chief.section_minimal.inf_eq_bot_or_le (N := K)).resolve_left fun he =>
    x.nontrivial (Subtype.ext (mem_bot.mp (show x.point.val ∈ (⊥ : Subgroup (G ⧸ x.B)) from
      he ▸ (show x.point.val ∈ x.S ⊓ K from ⟨x.point.property,hv⟩))))

def K := normalClosure {g | g ∈ x.seed :: x.low}

instance normal : x.K.Normal := by unfold K; infer_instance

theorem seed_mem : x.seed ∈ x.K := subset_normalClosure List.mem_cons_self

theorem above : x.project.ker ≤ x.K := by
  rw [← x.kernel,listGroup,closure_le]
  exact fun _ h => subset_normalClosure (List.mem_cons_of_mem _ h)

theorem fills [Finite G] : x.K = ⊤ ↔ IsSimpleGroup x.S := by
  constructor
  · intro he
    have h : SimpleAt x.point.val := x.atom
    obtain ⟨_,A,hs,ha,hv⟩ := h.down
    obtain ⟨hn,_⟩ := Component.direct x.point x.nontrivial x.spans hs hv
    have hl : x.K ≤ A.comap x.project := by
      apply normalClosure_le_normal
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact hv
      exact x.project.ker_le_comap _ (x.kernel ▸ subset_closure hg)
    have ht : A = ⊤ := by
      rw [he,← map_le_iff_le_comap,Subgroup.map_top_of_surjective _ x.onto] at hl
      exact top_unique hl
    exact (MulEquiv.subgroupCongr ht |>.trans Subgroup.topEquiv).symm.isSimpleGroup
  · intro hs
    have ht : x.K.map x.project = ⊤ :=
      (x.normal.map _ x.onto).eq_bot_or_eq_top.resolve_left fun he =>
        x.nontrivial (mem_bot.mp (he ▸ mem_map_of_mem _ x.seed_mem))
    rw [← comap_map_eq_self x.above,ht,Subgroup.comap_top]

variable [Fintype X] [DecidableEq X] [DecidableEq G] (D : Domain G X)

def simple : Decidable (IsSimpleGroup x.S) :=
  let E := D.restrict x.U
  let t := E.normal x.gens (x.seed :: x.low)
  let _ := Finite.of_injective _ D.faithful
  decidable_of_iff (x.gens.all (E.member t) = true) (by
    rw [← x.fills,List.all_eq_true,← top_le_iff,← x.generated,listGroup,closure_le]
    have he : listGroup t = x.K := E.normal_eq x.generated _
    simp only [E.member_iff,he]
    rfl)

end Candidate
end GI.Height.Compute

