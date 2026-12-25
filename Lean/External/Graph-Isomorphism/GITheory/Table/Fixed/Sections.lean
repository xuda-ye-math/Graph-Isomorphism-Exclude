module

public import GITheory.Table.Fixed.Component

@[expose] public section

/-!
# Section lemmas for the one-element normal split

Every finite nontrivial group has a simple subnormal subgroup, obtained
by taking an inclusion-minimal nontrivial subnormal subgroup. This proof
supplies no algorithm for locating it.
-/

namespace GI.Tables.Fixed.Component

open Subgroup

variable {G : Type*} [Group G]

theorem exists_subnormal (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    ∃ A : Subgroup G, A.IsSubnormal ∧ IsSimpleGroup A := by
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective
  let s := {K : Subgroup G | K.IsSubnormal ∧ K ≠ ⊥}
  obtain ⟨A, ⟨hs,ha⟩, hmin⟩ := (Set.toFinite s).exists_minimal
    ⟨⊤, IsSubnormal.top, top_ne_bot⟩
  have : Nontrivial A := A.nontrivial_iff_ne_bot.mpr ha
  refine ⟨A, hs, ⟨fun K hk => ?_⟩⟩
  by_cases he : K.map A.subtype = ⊥
  · exact Or.inl (Subgroup.map_injective A.subtype_injective
      (he.trans (Subgroup.map_bot _).symm))
  have hu := hmin ⟨hk.isSubnormal.trans' hs, he⟩ (map_subtype_le K)
  right
  apply Subgroup.map_injective A.subtype_injective
  rw [Subgroup.map_top, subtype_range]
  exact le_antisymm (map_subtype_le K) hu

variable {B U : Subgroup G} [B.Normal] [U.Normal]

theorem chief (h : B < U)
    (hm : let _ := ChiefStep.section_normal (B := B) (U := U)
          MinimalNormal (ChiefStep.sectionGroup B U)) : ChiefStep B U := by
  let q := QuotientGroup.mk' B
  have hq : q.ker = B := QuotientGroup.ker_mk' B
  refine ⟨h, fun N hn hb hu => ?_⟩
  rcases hm.minimal (N.map q) (hn.map q (QuotientGroup.mk'_surjective B))
      (Subgroup.map_mono hu) with he | he
  · exact Or.inl (le_antisymm (((Subgroup.map_eq_bot_iff _).mp he).trans hq.le) hb)
  · right
    rw [← comap_map_eq_self (hq.le.trans hb), ← comap_map_eq_self (hq.le.trans h.le), he]

end GI.Tables.Fixed.Component
