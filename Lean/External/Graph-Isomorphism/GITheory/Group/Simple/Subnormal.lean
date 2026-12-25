module

public import GITheory.Group.Sift
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.IsSubnormal
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

@[expose] public section

/-!
# Subnormal subgroups of the symmetric and alternating groups

The alternating subgroup is simple and perfect from degree five.
Every proper subnormal subgroup of the symmetric group lies inside
a proper normal subgroup, and any nontrivial such normal subgroup
contains the alternating group. Index two rules out any further
intermediate subgroup.
-/

namespace GI.Alternating

open Equiv

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem perfect (hx : 5 ≤ Nat.card X) : Group.IsPerfect (alternatingGroup X) :=
  ⟨commutator_alternatingGroup_eq_top hx⟩

theorem normal_trichotomy (hx : 5 ≤ Nat.card X) (H : Subgroup (Perm X)) [H.Normal] :
    H = ⊥ ∨ H = alternatingGroup X ∨ H = ⊤ := by
  rcases H.bot_or_nontrivial with h | h
  · exact Or.inl h
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have ha := Perm.alternatingGroup_le_of_normal hx h
  rcases ha.eq_or_lt with he | hl
  · exact Or.inr (Or.inl he.symm)
  have hc := subgroup_doubles hl
  have he := (alternatingGroup X).index_mul_card
  rw [alternatingGroup.index_eq_two] at he
  rw [he] at hc
  refine Or.inr (Or.inr (by_contra fun hn => ?_))
  have hlt := Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hn)
  rw [Subgroup.card_top] at hlt
  exact hlt.not_ge hc

theorem subnormal_trichotomy (hx : 5 ≤ Nat.card X) (H : Subgroup (Perm X))
    (h : H.IsSubnormal) : H = ⊥ ∨ H = alternatingGroup X ∨ H = ⊤ := by
  rcases h.lt_normal with he | ⟨K, hn, hk, hlt⟩
  · exact Or.inr (Or.inr he)
  rcases normal_trichotomy hx K with hbot | ha | htop
  · exact Or.inl (bot_unique (hk.trans hbot.le))
  · subst K
    have hs : (H.subgroupOf (alternatingGroup X)).IsSubnormal := h.subgroupOf
    rcases hs.eq_bot_or_top_of_isSimpleGroup (alternatingGroup.isSimpleGroup hx) with hb | ht
    · left
      rw [← Subgroup.map_subgroupOf_eq_of_le hk, hb, Subgroup.map_bot]
    · exact Or.inr (Or.inl (le_antisymm hk (Subgroup.subgroupOf_eq_top.mp ht)))
  · exact False.elim (hlt.ne htop)

theorem subnormal_normal (hx : 5 ≤ Nat.card X) (H : Subgroup (Perm X))
    (h : H.IsSubnormal) : H.Normal := by
  rcases subnormal_trichotomy hx H h with rfl | rfl | rfl <;> infer_instance

end GI.Alternating
