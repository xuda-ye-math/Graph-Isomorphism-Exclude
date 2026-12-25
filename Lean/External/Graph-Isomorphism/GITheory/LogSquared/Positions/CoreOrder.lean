module

public import GITheory.LogSquared.Positions.ScalarDegree
public import GITheory.LogSquared.Positions.LogSquare

@[expose] public section

/-!
# Fourteen trials suffice at the class-two order threshold
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}

open GI.Linear Subgroup
open scoped GI.Linear
variable [Finite V] [IsSimpleGroup T] [Group.IsPerfect T] {p : J →* T}
    (c : Critical p) {A F : Subgroup J} [A.Normal] [F.Normal]
    (h : Linear.Core A F) (hf : ¬ F ≤ center J)
include c h

omit [F.Normal] [IsSimpleGroup T] [Group.IsPerfect T] in
theorem Critical.scalar_center : A ≤ center J := by
  have := c.perfect
  have := h.abelian
  exact abelian_central c.primitive _

include hf

omit [IsSimpleGroup T] [Group.IsPerfect T] in
theorem Critical.three : 3 ≤ Nat.card (scalars J) := by
  have := c.primitive.1.nontrivial
  have ha := c.scalar_center h
  have hne : A ≠ ⊥ := by
    intro he
    have e := h.comm
    rw [he] at e
    have : IsMulCommutative F := le_centralizer_iff_isMulCommutative.mp
      (commutator_eq_bot_iff_le_centralizer.mp (bot_unique e))
    have := c.perfect
    exact hf (abelian_central c.primitive _)
  have : Nontrivial A := (Subgroup.nontrivial_iff_ne_bot A).mpr hne
  have h1 : 1 < Nat.card A := Finite.one_lt_card
  have h2 := center_lt A ha
  omega

theorem Critical.order_core :
    Nat.card J < (Nat.card (scalars J))^2 *
      Nat.card (F ⧸ A.subgroupOf F)^(Nat.log 2 (Nat.card (F ⧸ A.subgroupOf F)) + 1) := by
  have := c.primitive.1.nontrivial
  let r := Simple.conjugation (MulEquiv.refl F)
  have hr : r.ker ≤ center J := by
    rw [show r.ker = Subgroup.centralizer (F : Set J) from Simple.conjugation_kernel _]
    exact c.centralizer_le F hf
  have hu := center_lt r.ker hr
  have hv := center_lt A (c.scalar_center h)
  have he := h.automorphisms c.primitive
  rw [← r.ker.card_mul_index,index_ker,pow_two,mul_assoc]
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hu (Nat.card_pos (α := r.range))) ?_
  apply Nat.mul_le_mul_left
  exact r.range.card_le_card_group.trans (he.trans (Nat.mul_le_mul_right _ hv.le))

theorem Critical.order_trials (hm : 15 ≤ finrank (scalars J) V) :
    Nat.card J ^ 4 < Nat.card V ^ 14 := by
  let _ : Field (scalars J) := (schur c.primitive.1).toField
  have := scalar_finite (J := J)
  let _ : Module.Finite (scalars J) V := Module.Finite.of_finite
  have hle := Trial.order_price (c.three h hf) hm Nat.card_pos (scalar_degree h c.primitive)
  rw [Module.natCard_eq_pow_finrank (K := scalars J) (V := V)]
  exact lt_of_lt_of_le (Nat.pow_lt_pow_left (c.order_core h hf) (by decide)) hle

end Test

end GI.LogSquared.Positions
end

