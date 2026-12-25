module

public import GITheory.Group.Simple.Homogeneous

@[expose] public section

/-!
# Minimal normal subgroups

A finite nontrivial normal subgroup contains a minimal normal subgroup
of the ambient group. Conjugating a nontrivial quotient map on a
minimal normal subgroup produces a jointly faithful family of maps.
-/

namespace GI

variable {G H : Type*} [Group G] [Group H]

structure MinimalNormal (M : Subgroup G) [M.Normal] : Prop where
  nontrivial : M ≠ ⊥
  minimal : ∀ K : Subgroup G, K.Normal → K ≤ M → K = ⊥ ∨ K = M

theorem exists_minimalNormal [Finite G] (N : Subgroup G) [hn : N.Normal] (hne : N ≠ ⊥) :
    ∃ M : Subgroup G, ∃ _ : M.Normal, M ≤ N ∧ MinimalNormal M := by
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective
  let s := {K : Subgroup G | K.Normal ∧ K ≤ N ∧ K ≠ ⊥}
  obtain ⟨M, ⟨hm, hle, h⟩, hmin⟩ := (Set.toFinite s).exists_minimal ⟨N, hn, le_rfl, hne⟩
  refine ⟨M, hm, hle, h, ?_⟩
  intro K hk hkm
  by_cases he : K = ⊥
  · exact Or.inl he
  · exact Or.inr (le_antisymm hkm (hmin ⟨hk, hkm.trans hle, he⟩ hkm))

namespace MinimalNormal

variable {M N : Subgroup G} [hm : M.Normal] [hn : N.Normal] (h : MinimalNormal M)
include h

theorem inf_eq_bot_or_le : M ⊓ N = ⊥ ∨ M ≤ N := by
  rcases h.minimal (M ⊓ N) inferInstance inf_le_left with he | he
  · exact Or.inl he
  · exact Or.inr (he.symm.le.trans inf_le_right)

theorem distinct_centralize (h' : MinimalNormal N) (hne : M ≠ N) :
    M ≤ Subgroup.centralizer (N : Set G) := by
  apply Subgroup.commutator_eq_bot_iff_le_centralizer.mp
  apply bot_unique
  refine (Subgroup.commutator_le_inf M N).trans ?_
  rcases h.inf_eq_bot_or_le (N := N) with he | he
  · exact he.le
  · exact False.elim (hne ((h'.minimal M hm he).resolve_left h.nontrivial))

theorem normalCore_eq_bot (K : Subgroup M) (hk : K ≠ ⊤) :
    (K.map M.subtype).normalCore = ⊥ := by
  let U := K.map M.subtype
  have hle : U.normalCore ≤ M := U.normalCore_le.trans (Subgroup.map_subtype_le K)
  refine (h.minimal U.normalCore inferInstance hle).resolve_right ?_
  intro he
  have hu : U = M := le_antisymm (Subgroup.map_subtype_le K) (he.symm.le.trans U.normalCore_le)
  apply hk
  apply Subgroup.map_injective M.subtype_injective
  rw [Subgroup.map_top, Subgroup.subtype_range]
  exact hu

theorem separates [Nontrivial H] (p : M →* H) (hp : Function.Surjective p) (x : M)
    (hx : ∀ g : G, p (MulAut.conjNormal g x) = 1) : x = 1 := by
  have hk : p.ker ≠ ⊤ := by
    intro he
    obtain ⟨t, ht⟩ := exists_ne (1 : H)
    obtain ⟨y, rfl⟩ := hp t
    exact ht (MonoidHom.mem_ker.mp (he.symm ▸ Subgroup.mem_top y))
  have hc : x.val ∈ (p.ker.map M.subtype).normalCore := by
    intro g
    exact ⟨MulAut.conjNormal g x, hx g, MulAut.conjNormal_apply g x⟩
  rw [h.normalCore_eq_bot p.ker hk, Subgroup.mem_bot] at hc
  exact Subtype.ext hc

theorem restriction_injective (p : G →* H) (hnot : ¬ M ≤ p.ker) :
    Function.Injective (p.comp M.subtype) := by
  have he := (h.inf_eq_bot_or_le (N := p.ker)).resolve_right hnot
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro x hx
  have hm' : x.val ∈ M ⊓ p.ker := ⟨x.property, hx⟩
  rw [he, Subgroup.mem_bot] at hm'
  exact Subgroup.mem_bot.mpr (Subtype.ext hm')

theorem simple_restriction [IsSimpleGroup H] (p : G →* H) (hp : Function.Surjective p) :
    M ≤ p.ker ∨ Function.Bijective (p.comp M.subtype) := by
  by_cases hk : M ≤ p.ker
  · exact Or.inl hk
  refine Or.inr ⟨h.restriction_injective p hk, ?_⟩
  have he := (hm.map p hp).eq_bot_or_eq_top.resolve_left (mt (Subgroup.map_eq_bot_iff _).mp hk)
  intro y
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp (show y ∈ M.map p from he.symm ▸ Subgroup.mem_top y)
  exact ⟨⟨x, hx⟩, rfl⟩

end MinimalNormal

end GI
