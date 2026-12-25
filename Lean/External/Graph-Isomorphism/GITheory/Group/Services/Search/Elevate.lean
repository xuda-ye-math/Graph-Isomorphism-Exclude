module

public import GITheory.Group.Services.Search.Piece
public import GITheory.Group.Services.Radical
public import GITheory.Table.Fixed.Sections

@[expose] public section

/-!
# Passing a normal piece to the surrounding group

Conjugates of a solvable normal subgroup of S stay in the solvable
radical of S. For a nonabelian minimal normal subgroup of S, any
nontrivial member of a simple subnormal subgroup already generates its
whole ambient normal closure. The one-element criterion gives minimality.
-/

namespace GI.Service

open Subgroup

variable {G : Type*} [Group G] [Finite G] {S : Subgroup G} [hS : S.Normal]
    {A : Subgroup S} [hA : A.Normal]

theorem solvable_hull [Group.IsSolvable A] : Group.IsSolvable (hull A) := by
  obtain ⟨c⟩ := ChiefSeries.exists_for (⊤ : Subgroup S)
  let R := c.intersection
  have : (R.map S.subtype).Normal := by
    constructor
    rintro _ ⟨a,ha,rfl⟩ g
    let f := (MulAut.conjNormal g : MulAut S)
    let T := R.map f.toMonoidHom
    have : T.Normal := (inferInstance : R.Normal).map _ f.surjective
    have : Group.IsSolvable T := Group.isSolvable_of_isSolvable_injective
      (f := (f.subgroupMap R).symm.toMonoidHom) (f.subgroupMap R).symm.injective
    exact ⟨f a,c.le_intersection T (show f a ∈ T from ⟨a,ha,rfl⟩),MulAut.conjNormal_apply g a⟩
  have hl : hull A ≤ R.map S.subtype :=
    normalClosure_le_normal (map_mono (c.le_intersection A))
  have : Group.IsSolvable (R.map S.subtype) := Group.isSolvable_of_isSolvable_injective
    (f := (R.equivMapOfInjective S.subtype S.subtype_injective).symm.toMonoidHom)
    (R.equivMapOfInjective S.subtype S.subtype_injective).symm.injective
  exact Group.isSolvable_of_isSolvable_injective (inclusion_injective hl)

omit [Finite G] [S.Normal] in
theorem perfect_hull (hm : MinimalNormal A) (ha : ¬ IsMulCommutative A) :
    Group.IsPerfect (hull A) := by
  have he := (hm.minimal ⁅A,A⁆ inferInstance (commutator_le_self A)).resolve_left
    (mt (fun h => le_centralizer_iff_isMulCommutative.mp
      (commutator_eq_bot_iff_le_centralizer.mp h)) ha)
  have hl : A.map S.subtype ≤ hull A := subset_normalClosure
  have hi := commutator_mono hl hl
  rw [← map_commutator,he] at hi
  exact isPerfect_iff.mpr (le_antisymm (commutator_le_self _) (normalClosure_le_normal hi))

theorem minimal_hull (hm : MinimalNormal A) (ha : ¬ IsMulCommutative A) :
    MinimalNormal (hull A) := by
  have := perfect_hull hm ha
  let V := hull A
  let L := (A.map S.subtype).subgroupOf V
  have hl : A.map S.subtype ≤ V := subset_normalClosure
  have : Nontrivial A := A.nontrivial_iff_ne_bot.mpr hm.nontrivial
  let e := (A.equivMapOfInjective S.subtype S.subtype_injective).trans
    (subgroupOfEquivOfLe hl).symm
  have : Nontrivial L := e.injective.nontrivial
  obtain ⟨B,hs,hb⟩ := Tables.Fixed.Component.exists_subnormal L
  obtain ⟨b,hb'⟩ := exists_ne (1 : B)
  let v : V := b.val.val
  have hv : v ≠ 1 := fun he => hb' (Subtype.ext (Subtype.ext he))
  have hs' : L.IsSubnormal := (hA.isSubnormal.trans' hS.isSubnormal).subgroupOf
  have : IsSimpleGroup (B.map L.subtype) :=
    (B.equivMapOfInjective L.subtype L.subtype_injective).symm.isSimpleGroup
  apply Tables.Fixed.Component.minimal v hv _ (hs.trans' hs') (mem_map_of_mem _ b.property)
  intro N hN hn
  obtain ⟨a,ha',he⟩ := (show v.val ∈ A.map S.subtype from b.val.property)
  apply hull_le
  exact hm.inf_eq_bot_or_le.resolve_left fun h => by
    have hx : a ∈ A ⊓ N.subgroupOf S := ⟨ha',show S.subtype a ∈ N from he.symm ▸ hn⟩
    rw [h,mem_bot] at hx
    exact hv (Subtype.ext (he.symm.trans (congrArg S.subtype hx)))

end GI.Service
