module

public import GITheory.Group.Classification.Primitive
public import GITheory.Group.Semisimple.Primitive
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

@[expose] public section

/-!
# Minimal index and faithful permutation degree

The existing quantity `Simple.minIndex T` is the infimum of the indices
of proper subgroups of `T`. A moved point bounds it from above in every
faithful permutation representation. For a finite simple group the
least index is attained and the corresponding coset action is faithful.
-/

namespace GI.Simple

variable {T : Type*} [Group T] [Finite T] {d : ℕ}

theorem minIndex_le_of_embedsSym [Nontrivial T] (h : EmbedsSym d T) :
    minIndex T ≤ d := by
  obtain ⟨K,hK,hd⟩ := h.maximal
  exact (minIndex_le K hK.ne_top).trans hd

theorem embedsSym_iff_minIndex_le [IsSimpleGroup T] :
    EmbedsSym d T ↔ minIndex T ≤ d := by
  refine ⟨minIndex_le_of_embedsSym,fun hd => ?_⟩
  have hn : {n : ℕ | ∃ K : Subgroup T, K ≠ ⊤ ∧ K.index = n}.Nonempty :=
    ⟨_,⊥,bot_ne_top,rfl⟩
  obtain ⟨K,hK,he⟩ := Nat.sInf_mem hn
  exact embedsSym_of_index K hK (he.le.trans hd)

theorem five_le_minIndex [IsSimpleGroup T] [Group.IsPerfect T] :
    5 ≤ minIndex T := by
  by_contra! h
  obtain ⟨p,hp⟩ := embeds_minIndex T
  have : Group.IsSolvable (Equiv.Perm (Fin (minIndex T))) :=
    Equiv.Perm.isSolvable (by rw [Nat.card_fin]; omega)
  exact Group.IsPerfect.not_isSolvable T (Group.isSolvable_of_isSolvable_injective hp)

end GI.Simple
