module

public import GITheory.Group.Linear.Clifford.Family

@[expose] public section

/-!
# Permutations of commuting perfect components

On a primitive module each active perfect factor can be removed while
shrinking a common simple constituent to at most half the dimension.
The full symmetric group on the factors therefore has order at most
the square of the number of vectors.
-/

namespace GI.Abelian.Heavy.Normalizer

open GI.Linear

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, Group.IsPerfect (G i)]
    {F : Type*} [Field F] [Finite F]

theorem factorial_simple {V : Type*} [AddCommGroup V] [Module F V] [Finite V]
    {s : Finset ι} {f : ∀ i, G i →* (V ≃ₗ[F] V)}
    (hs : Family.Simple s f) (ha : Family.Active s f) (hc : Family.Commuting s f) :
    s.card ≤ Nat.card V ∧ s.card.factorial ≤ Nat.card V^2 := by
  classical
  by_cases h : s.card ≤ 1
  · exact ⟨h.trans Nat.card_pos,(Nat.factorial_le h).trans (Nat.one_le_pow _ _ Nat.card_pos)⟩
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  obtain ⟨U,hu,ha',hs',hu'⟩ := hs.shrink ha hc hi
  have he : s.card = (s.erase i).card + 1 := (Finset.card_erase_add_one hi).symm
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase i).card)
  have := ha'.nontrivial hj
  have hn : 1 < Nat.card U := Finite.one_lt_card
  obtain ⟨h₁,h₂⟩ := factorial_simple hs' ha'
    (hu.restrict_commuting (hc.mono (Finset.erase_subset _ _)))
  have hl : s.card ≤ Nat.card V := by
    apply le_trans _ hu'
    rw [pow_two]
    nlinarith
  refine ⟨hl,?_⟩
  rw [pow_two,he,Nat.factorial_succ]
  exact Nat.mul_le_mul (he ▸ hl) (h₂.trans hu')
termination_by s.card
decreasing_by omega

theorem permutations [Fintype ι] {V : Type*} [AddCommGroup V] [Module F V] [Finite V]
    {f : ∀ i, G i →* (V ≃ₗ[F] V)} {H : Subgroup (V ≃ₗ[F] V)} {b : ι → ℕ}
    (hm : Family.Permuted Finset.univ f b H) (hp : Linear.Primitive H)
    (ha : Family.Active Finset.univ f) (hc : Family.Commuting Finset.univ f) :
    Nat.card (Equiv.Perm ι) ≤ Nat.card V^2 := by
  obtain ⟨U,hu,ha',hs⟩ := hm.common hp ha
  rw [Nat.card_perm,Nat.card_eq_fintype_card,← Finset.card_univ]
  exact (factorial_simple hs ha' (hu.restrict_commuting hc)).2.trans
    (Nat.pow_le_pow_left (Nat.card_le_card_of_injective _ U.subtype_injective) _)

end GI.Abelian.Heavy.Normalizer
