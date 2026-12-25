module

public import GIReduce.Vector.Affine.Search.Run

@[expose] public section

/-!
# Searching below a normal subgroup

Find an atom in K/B, regarded as a subnormal atom of G/B. All normal
closures and derived steps are then taken in G, preserving the original
normality invariant. The upper subgroup remains inside K.
-/

namespace GI.Vector.Affine.Search.Node

open GI.Service GI.ChiefStep Subgroup GI.FiniteAlgebra.Transport

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (B K : Node G (Fintype.card X))

def belowAtom (h : B.group < K.group) :
    {g : K.group // SimpleAt (QuotientGroup.mk' B.group g.val)} := by
  have := B.section_nontrivial K h
  let q : K.group →* sectionGroup B.group K.group :=
    (QuotientGroup.mk' B.group).subgroupMap K.group
  let t := (asMembers B.group B.gens B.generated).map (inclusion h.le)
  have ht : listGroup t = q.ker := by
    rw [show t = _ from rfl,listGroup_map,asMembers_generated,Subgroup.map_top,inclusion_range]
    rw [show q = _ from rfl,Subgroup.ker_subgroupMap,QuotientGroup.ker_mk']
  let a := (D.restrict K.group).atom (fullList K.group K.gens K.generated)
    (fullList_eq _ _ _) q ((QuotientGroup.mk' _).subgroupMap_surjective _) t ht
  exact ⟨a.val,a.property.up section_normal.isSubnormal⟩

variable (s : List G) (hs : listGroup s = ⊤)

theorem descend_le (k : ℕ) (U : Node G (Fintype.card X)) (h : B.group < U.group)
    (he : Group.IsSolvable (sectionGroup B.group U.group))
    (hc : Nat.card U.group ≤ 2^k) :
    (B.descend D s hs k U h he hc).upper.group ≤ U.group := by
  induction k generalizing U with
  | zero =>
    have : Finite G := Finite.of_injective _ D.faithful
    have hn : Nontrivial U.group :=
      U.group.nontrivial_iff_ne_bot.mpr (bot_lt_iff_ne_bot.mp (bot_le.trans_lt h))
    exact False.elim (Finite.one_lt_card.not_ge hc)
  | succ k ih =>
    rw [descend]
    dsimp only
    split
    · exact le_rfl
    · exact (ih _ _ _ _).trans (B.decreases D U s hs h he).le

def insideStep (h : B.group < K.group) : {U : B.Head // U.upper.group ≤ K.group} := by
  let a := B.belowAtom D K h
  let U := B.grow D s hs a.val.val
  have hu : U.group ≤ K.group := B.grow_le D s hs a.val.val h.le a.val.property
  have hl := B.strict D s hs a.val.val a.property
  have hd := B.dichotomy D s hs a.val.val a.property
  letI := U.included D (B.derivedOver D U s hs)
  if ht : U.group ≤ (B.derivedOver D U s hs).group then
    have hp := (B.section_perfect D U s hs).mp ht
    have hn := B.section_nontrivial U hl
    exact ⟨⟨U,hl,.inr (hd.resolve_left (Group.IsPerfect.not_isSolvable _)),
      a.val.val,fun _ => ⟨B.grow_mem D s hs a.val.val,a.property⟩,1,Nat.succ_pos _⟩,hu⟩
  else
    have he := hd.resolve_right (fun h₁ => ht ((B.section_perfect D U s hs).mpr h₁.1))
    have : Finite G := Finite.of_injective _ D.faithful
    have hb : Nat.card U.group ≤ 2^(Fintype.card X ^ 2) := by
      have h₁ := card_le_degree_pow D.ρ D.faithful
      rw [← pow_two,show Nat.card X = Fintype.card X from Nat.card_eq_fintype_card] at h₁
      exact U.group.card_le_card_group.trans h₁
    let r := B.descend D s hs _ U hl he hb
    have : IsMulCommutative (sectionGroup B.group r.upper.group) := r.comm
    have := B.section_nontrivial r.upper r.strict
    exact ⟨⟨r.upper,r.strict,.inl r.comm,a.val.val,fun hp =>
      False.elim (Group.IsPerfect.not_isSolvable (sectionGroup B.group r.upper.group) inferInstance),
      r.steps+1,Nat.succ_le_succ r.bound⟩,(B.descend_le D s hs _ U hl he hb).trans hu⟩

end GI.Vector.Affine.Search.Node
