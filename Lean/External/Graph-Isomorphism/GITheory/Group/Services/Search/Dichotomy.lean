module

public import GITheory.Group.Services.Search.Atom
public import GITheory.Group.Services.Search.Solvable
public import GITheory.Group.Simple.NormalImages

@[expose] public section

/-!
# The ambient normal closure of an atom

If a simple subnormal subgroup is abelian then its ambient normal
closure is solvable. Otherwise the closure of any nonidentity element
is perfect and minimal normal. Thus a single derived subgroup test
distinguishes these outcomes without identifying the simple subgroup.
-/

namespace GI.Service.SimpleAt

open Subgroup GI.Tables.Fixed

variable {G : Type*} [Group G] {V : Subgroup G} [V.Normal] {g : V}

theorem down (ha : SimpleAt g.val) : SimpleAt g := by
  obtain ⟨hn,A,hs,_,hg⟩ := ha
  have hl : A ≤ V := by
    by_contra he
    have hm : g.val ∈ A ⊓ V := ⟨hg,g.property⟩
    rw [Component.simple_inf he,mem_bot] at hm
    exact hn hm
  exact ⟨fun he => hn (congrArg Subtype.val he),A.subgroupOf V,hs.subgroupOf,
    (subgroupOfEquivOfLe hl).isSimpleGroup,hg⟩

theorem spans [Finite G] (ha : SimpleAt g.val) (hs : Component.Spans g) :
    Group.IsSolvable V ∨ Group.IsPerfect V ∧ MinimalNormal V := by
  obtain ⟨hn,A,hsub,ha',hg⟩ := ha.down
  by_cases he : IsMulCommutative A
  · have hi := hsub.trans' (inferInstance : V.Normal).isSubnormal
    have : Group.IsSolvable (A.map V.subtype) :=
      Group.isSolvable_of_surjective (V.subtype.subgroupMap_surjective A)
    obtain ⟨L,hl,hsol,hLe⟩ := subnormal_solvable hi
    have hv := hs L hl (hLe (mem_map_of_mem _ hg))
    exact Or.inl (Group.isSolvable_of_isSolvable_injective (inclusion_injective hv))
  have : Group.IsPerfect A := Simple.perfect_of_nonabelian he
  have : Group.IsPerfect (A.map V.subtype) :=
    Group.IsPerfect.ofSurjective (V.subtype.subgroupMap_surjective A)
  have hp : Group.IsPerfect V := by
    have hl : A.map V.subtype ≤ V := map_subtype_le _
    have hd : A.map V.subtype ≤ ⁅V,V⁆ :=
      commutator_eq_self.ge.trans (commutator_mono hl hl)
    exact isPerfect_iff.mpr (le_antisymm (commutator_le_self _)
      (hs _ inferInstance (hd (mem_map_of_mem _ hg))))
  exact Or.inr ⟨hp,Component.minimal g hn hs hsub hg⟩

end GI.Service.SimpleAt
