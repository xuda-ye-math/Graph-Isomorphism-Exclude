module

public import GIReduce.Table.Fixed.Estimates.Search.Atom
public import GITheory.Group.Services.Search.Dichotomy

@[expose] public section

/-!
# A normal growth test from one quotient atom

Only a lifted permutation is needed. Its normal closure modulo the
current solvable subgroup is either solvable or a nonabelian chief
factor. Test perfectness by the computed commutator generators.
-/

namespace GI.Tables.Fixed.Node

open GI.ChiefStep GI.Service Subgroup

variable {d k : ℕ} {x : ImageTask d k} (B U K : Node x)

def derived : Node x where
  group := ⁅U.group,U.group⁆
  normal := inferInstance
  gens := NormalList.compute (RightAction.ofPerm x.P.subtype)
    (List.finRange x.b) x.gens (NormalList.commutators U.gens U.gens)
  generated := (NormalList.correct _ _ _ _ (by
    rw [RightAction.toPerm_ofPerm]; exact x.P.subtype_injective) List.mem_finRange
      x.generated).trans U.bracket
  length := by
    have h := NormalList.length_le (RightAction.ofPerm x.P.subtype)
      (List.finRange x.b) x.gens (NormalList.commutators U.gens U.gens)
      (by rw [RightAction.toPerm_ofPerm]; exact x.P.subtype_injective) List.mem_finRange
      (Fintype.card (Fin x.b) * Fintype.card (Fin x.b))
    simpa only [NormalList.compute, Nat.card_fin, Nat.pow_two] using h

def perfect := U.gens.all (Fibers.member x.base (U.derived.gens ++ B.gens))

theorem perfect_iff : B.perfect U ↔ Group.IsPerfect (sectionGroup B.group U.group) := by
  let q := QuotientGroup.mk' B.group
  have hp : B.perfect U ↔ U.group ≤ ⁅U.group,U.group⁆ ⊔ B.group := by
    rw [perfect,List.all_eq_true]
    simp only [Fibers.member_spec x.base _ _,listGroup_append,U.derived.generated,B.generated]
    change (∀ z ∈ U.gens, z ∈ ⁅U.group,U.group⁆ ⊔ B.group) ↔ _
    conv_rhs => lhs; rw [← U.generated]
    symm
    exact closure_le _
  rw [hp,Subgroup.isPerfect_iff,← map_commutator,le_antisymm_iff]
  have ht : ⁅U.group,U.group⁆.map q ≤ U.group.map q := map_mono (commutator_le_self _)
  rw [and_iff_right ht, map_le_iff_le_comap,comap_map_eq,QuotientGroup.ker_mk']

variable (a : B.Atom K)

theorem strict_grow : B.group < (B.grow a.elem).group :=
  lt_of_le_not_ge (B.le_grow _) fun he => a.outside (he (B.mem_grow _))

theorem atom_grows :
    let V := B.grow a.elem
    Group.IsSolvable (sectionGroup B.group V.group) ∨
      Group.IsPerfect (sectionGroup B.group V.group) ∧ ChiefStep B.group V.group := by
  let V := B.grow a.elem
  have := section_normal (B := B.group) (U := K.group)
  have := section_normal (B := B.group) (U := V.group)
  have hg : SimpleAt (B.image K a.elem a.inside) :=
    ⟨mt (B.image_one _ _ _).mp a.outside,a.simple⟩
  let v := B.image V a.elem (B.mem_grow _)
  have ha : SimpleAt v.val := hg.up (inferInstance : (sectionGroup B.group K.group).Normal).isSubnormal
  have hs : Component.Spans v := by
    intro N hn hv
    exact map_le_iff_le_comap.mpr (B.grow_le
      ((QuotientGroup.ker_mk' _).symm.le.trans ((QuotientGroup.mk' _).ker_le_comap _)) hv)
  exact (ha.spans hs).imp_right fun h => ⟨h.1,Component.chief (B.strict_grow K a) h.2⟩

theorem solvable_grow [Group.IsSolvable B.group]
    (hn : ¬ Group.IsPerfect (sectionGroup B.group (B.grow a.elem).group)) :
    Group.IsSolvable (B.grow a.elem).group := by
  let V := B.grow a.elem
  have hs := (B.atom_grows K a).resolve_right (fun h => hn h.1)
  apply Group.isSolvable_of_ker_le_range (inclusion (B.le_grow a.elem))
    ((QuotientGroup.mk' B.group).subgroupMap V.group)
  intro y hy
  exact ⟨⟨y.val,(QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val
    (MonoidHom.mem_ker.mp hy))⟩,rfl⟩

theorem chief_grow (hp : Group.IsPerfect (sectionGroup B.group (B.grow a.elem).group)) :
    ChiefStep B.group (B.grow a.elem).group := by
  have := B.nontrivial_section _ (B.strict_grow K a)
  exact ((B.atom_grows K a).resolve_left (Group.IsPerfect.not_isSolvable _)).2

end GI.Tables.Fixed.Node
