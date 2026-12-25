module

public import GITheory.Group.Linear.Exponent
public import GITheory.Group.Linear.Residual
public import GITheory.Group.Linear.Product

@[expose] public section

/-!
# Cost of the primitive linear group outside its radical-free residual

The cost of conjugation on the normal class-two subgroup is bounded
by |V|^10. Its centralizer contributes a cyclic group of order below
|V| and a quotient with trivial solvable radical. For solvable groups
the quotient is trivial.
-/

namespace GI.Linear

open Subgroup

variable {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    {H : Subgroup (V ≃ₗ[K] V)}

namespace Core

variable {A E : Subgroup H} [A.Normal] [E.Normal] (h : Core A E) (hp : Primitive H)
include h hp

omit [Finite K] [E.Normal] in
theorem centralizer_cost :
    abelianOrder (centralizer (E : Set H)) ≤ Nat.card V * abelianOrder (residual A E) := by
  have := h.abelian
  rw [abelianOrder.quotient (A.subgroupOf (centralizer (E : Set H)))]
  apply Nat.mul_le_mul_right
  apply (abelianOrder.le _).trans
  rw [Nat.card_congr (subgroupOfEquivOfLe h.central).toEquiv]
  exact (Scalar.card A hp).le

theorem cost : abelianOrder H ≤ (Nat.card V)^11 * abelianOrder (residual A E) := by
  let p := Simple.conjugation (MulEquiv.refl E)
  have he : p.ker = centralizer (E : Set H) := Simple.conjugation_kernel _
  have hi : abelianOrder p.range ≤ (Nat.card V)^10 :=
    (abelianOrder.le _).trans ((card_le_card_group _).trans (h.automorphism_cost hp))
  rw [abelianOrder.kernel p,he]
  exact (Nat.mul_le_mul (h.centralizer_cost hp) hi).trans (by
    rw [mul_right_comm,← pow_succ'])

theorem cost_with_factor :
    4 * abelianOrder H ≤ (Nat.card V)^13 * abelianOrder (residual A E) := by
  have := hp.1.nontrivial
  have h4 : 4 ≤ (Nat.card V)^2 := Nat.pow_le_pow_left Finite.one_lt_card 2
  exact (Nat.mul_le_mul h4 (h.cost hp)).trans (by rw [← mul_assoc,← pow_add])

omit [Finite K] hp in
theorem residual_solvable [Group.IsSolvable H] : abelianOrder (residual A E) = 1 := by
  have hs : Group.IsSolvable (residual A E) :=
    Group.isSolvable_of_surjective (QuotientGroup.mk'_surjective
      (A.subgroupOf (centralizer (E : Set H))))
  have he := h.radicalFree ⊤ inferInstance inferInstance
  have : Subsingleton (residual A E) := by
    constructor
    intro x y
    have h1 (x : residual A E) : x = 1 := mem_bot.mp (he ▸ (mem_top x))
    exact (h1 x).trans (h1 y).symm
  exact abelianOrder.of_subsingleton _

end Core

universe u

def ResidualBound (c : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (V : Type u) [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (H : Subgroup (V ≃ₗ[ZMod p] V)), Primitive H →
    ∀ A E : Subgroup H, ∀ [A.Normal] [E.Normal], Core A E →
      RadicalFree (Core.residual A E) → Nontrivial (Core.residual A E) →
      abelianOrder (Core.residual A E) ≤ (Nat.card V)^c

theorem ResidualBound.primitive {c : ℕ} (bound : ResidualBound.{u} c) :
    PrimitiveBound.{u} (13+c) := by
  intro p _ V _ _ _ H hp
  obtain ⟨A,E,_,_,_,h⟩ := Core.exists_for H
  rw [pow_add]
  apply (h.cost_with_factor hp).trans
  apply Nat.mul_le_mul_left
  rcases subsingleton_or_nontrivial (Core.residual A E) with hs | hn
  · rw [abelianOrder.of_subsingleton]
    exact Nat.one_le_pow _ _ Nat.card_pos
  exact bound p V H hp A E h h.radicalFree hn

end GI.Linear
