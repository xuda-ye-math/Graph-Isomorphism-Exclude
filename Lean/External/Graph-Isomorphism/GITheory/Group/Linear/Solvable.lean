module

public import GITheory.Group.Linear.Primitive

@[expose] public section

/-!
# Elementary polynomial order bound for solvable affine groups

The estimate on the class-two subgroup closes the primitive linear
case. In an imprimitive representation the stabilizer images on all
summands are again solvable and irreducible, so the permutation
estimate absorbs the full cost of passing to the summands.
-/

namespace GI

namespace Linear

variable {K : Type*} [Field K] [Finite K]

theorem solvable_irreducible (V : Type*) [AddCommGroup V] [Module K V] [Finite V]
    (H : Subgroup (V ≃ₗ[K] V)) [Group.IsSolvable H] (hi : Irreducible H.subtype) :
    4 * abelianOrder H ≤ (Nat.card V)^13 := by
  classical
  by_cases h : ∀ t, 2 ≤ t → IsEmpty (Blocks H t)
  · obtain ⟨A,E,_,_,_,core⟩ := Core.exists_for H
    have he := core.cost_with_factor ⟨hi,h⟩
    rwa [core.residual_solvable,mul_one] at he
  push Not at h
  obtain ⟨t,ht,⟨B⟩⟩ := h
  apply B.product (le_refl 4) ht
  intro i
  have := B.smaller ht i
  have : Group.IsSolvable (B.restrict i).range :=
    Group.isSolvable_of_surjective (B.restrict i).rangeRestrict_surjective
  exact solvable_irreducible (B.space i) (B.restrict i).range (B.irreducible i hi).range
termination_by Nat.card V

end Linear

namespace RightAction.Primitive

open scoped Linear

variable {G X : Type*} [Group G] [Finite G] [Group.IsSolvable G] {ρ : RightAction G X}

theorem solvable_affine (h : ρ.Primitive) (hf : Function.Injective ρ.toPerm)
    {M : Subgroup G} [M.Normal] [IsMulCommutative M] (hne : M ≠ ⊥) :
    4 * Nat.card G ≤ (Nat.card X)^14 := by
  obtain ⟨p,_,V,_,_,_,σ,_,hi,hcard,he⟩ := h.affine_image hf hne
  have : Group.IsSolvable σ.range := Group.isSolvable_of_surjective σ.rangeRestrict_surjective
  have hu := Linear.solvable_irreducible V σ.range hi.range
  rw [← abelianOrder.of_solvable,he,← hcard,pow_succ' _ 13,mul_left_comm]
  exact Nat.mul_le_mul_left _ hu

theorem solvable_polynomial (h : ρ.Primitive) (hf : Function.Injective ρ.toPerm)
    [Nonempty X] [Finite X] : Nat.card G ≤ (Nat.card X)^14 := by
  rcases subsingleton_or_nontrivial G with hs | hn
  · rw [Nat.card_unique]
    exact Nat.one_le_pow _ _ Nat.card_pos
  obtain ⟨M,_,_,hm⟩ := exists_minimalNormal (⊤ : Subgroup G) top_ne_bot
  have := hm.abelian_of_solvable
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans
    (h.solvable_affine hf hm.nontrivial)

end RightAction.Primitive
end GI
