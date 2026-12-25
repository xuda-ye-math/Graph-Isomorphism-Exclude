module

public import GITheory.Group.Linear.ClassTwo

@[expose] public section

/-!
# The residual centralizer has trivial solvable radical

The radical of a finite normal subgroup is characteristic there.
The radical of the centralizer of E is therefore normal in the
ambient group and lies in A by maximality of E. In the quotient by
A every solvable normal subgroup is trivial.
-/

namespace GI

variable {G : Type*} [Group G]

def RadicalFree (G : Type*) [Group G] : Prop :=
  ∀ K : Subgroup G, K.Normal → Group.IsSolvable K → K = ⊥

theorem ChiefSeries.intersection_characteristic (c : ChiefSeries G ⊤) :
    c.intersection.Characteristic := by
  apply Subgroup.characteristic_iff_map_le.mpr
  intro e
  have := (c.intersection_normal).map e.toMonoidHom e.surjective
  have : Group.IsSolvable (c.intersection.map e.toMonoidHom) :=
    Group.isSolvable_of_surjective (e.toMonoidHom.subgroupMap_surjective _)
  exact c.le_intersection _

theorem RadicalFree.quotient (A : Subgroup G) [A.Normal] [Group.IsSolvable A]
    (h : ∀ K : Subgroup G, K.Normal → Group.IsSolvable K → K ≤ A) :
    RadicalFree (G ⧸ A) := by
  intro K hn hs
  let p := QuotientGroup.mk' A
  have ha : A ≤ K.comap p := by
    intro x hx
    rw [Subgroup.mem_comap,QuotientGroup.mk'_apply,(QuotientGroup.eq_one_iff x).mpr hx]
    exact K.one_mem
  have hc : Group.IsSolvable (K.comap p) := by
    apply Group.isSolvable_of_ker_le_range (Subgroup.inclusion ha) (p.subgroupComap K)
    intro x hx
    have he : p x.val = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    exact ⟨⟨x.val,(QuotientGroup.eq_one_iff _).mp he⟩,rfl⟩
  have he := (Subgroup.map_eq_bot_iff (K.comap p) (f := p)).mpr
    (show K.comap p ≤ p.ker from (h _ inferInstance hc).trans (QuotientGroup.ker_mk' A).ge)
  rwa [Subgroup.map_comap_eq,MonoidHom.range_eq_top.mpr
    (QuotientGroup.mk'_surjective A),top_inf_eq] at he

namespace Linear.Core

open Subgroup

abbrev residual (A E : Subgroup G) [A.Normal] :=
  (centralizer (E : Set G)) ⧸ A.subgroupOf (centralizer (E : Set G))

variable [Finite G] {A E : Subgroup G} [A.Normal] [E.Normal] (h : Core A E)
include h

omit [A.Normal] in
theorem radical_le (N : Subgroup (centralizer (E : Set G))) [N.Normal] [Group.IsSolvable N] :
    N ≤ A.subgroupOf (centralizer (E : Set G)) := by
  let C := centralizer (E : Set G)
  obtain ⟨c⟩ := ChiefSeries.exists_for (⊤ : Subgroup C)
  have := c.intersection_characteristic
  have : Group.IsSolvable (c.intersection.map C.subtype) :=
    Group.isSolvable_of_surjective (C.subtype.subgroupMap_surjective _)
  have hle := h.solvable_le (c.intersection.map C.subtype) (map_subtype_le _)
  exact le_trans (c.le_intersection N) (map_le_iff_le_comap.mp hle)

theorem radicalFree : RadicalFree (residual A E) := by
  have hs : Group.IsSolvable (A.subgroupOf (centralizer (E : Set G))) := by
    have := h.abelian
    exact Group.isSolvable_of_surjective (f := (subgroupOfEquivOfLe h.central).symm.toMonoidHom)
      (subgroupOfEquivOfLe h.central).symm.surjective
  exact RadicalFree.quotient _ (fun N _ _ => h.radical_le N)

end Linear.Core
end GI
