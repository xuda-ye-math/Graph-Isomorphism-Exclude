module

public import GITheory.Bound.Enumeration.Local
public import GITheory.FPT.Estimates
public import GITheory.Group.Height.Outer.Order.Exceptional
public import GITheory.Group.Semisimple.Outer

@[expose] public section

/-!
# Automorphisms of a simple section

The alternating case uses the outer group of order two. The remaining
families have a uniform generator bound. The permutation embedding is
required only for the final comparison with the degree scale.
-/

namespace GI.Enumeration.Local

open GI.Simple

variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] {d : ℕ}

theorem automorphisms_le_power (main : GI.CFSG.Factors) {k : ℕ} (hk : 20282 ≤ k) :
    Nat.card (MulAut T) ≤ Nat.card T ^ k := by
  by_cases ha : NaturalAlternating T
  · have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (Simple.inner T)
    rw [← Nat.card_congr
      (show T ≃* Simple.inner T from MonoidHom.ofInjective conj_injective).toEquiv] at h
    change Nat.card (MulAut T) = Nat.card (Outer T) * Nat.card T at h
    rw [h, ha.outer_card]
    have htwo : 2 ≤ Nat.card T := Finite.one_lt_card
    exact (Nat.mul_le_mul_right _ htwo).trans
      ((pow_two _).symm.le.trans (Nat.pow_le_pow_right Nat.card_pos ((by decide : 2 ≤ 20282).trans hk)))
  have extend {j : ℕ} (h : Nat.card (MulAut T) ≤ Nat.card T ^ j) (hjk : j ≤ k) :
      Nat.card (MulAut T) ≤ Nat.card T ^ k := h.trans (Nat.pow_le_pow_right Nat.card_pos hjk)
  exact extend (main.aut_power ha) hk

theorem factor_automorphisms_of_le (main : GI.CFSG.Factors) (ht : EmbedsSym d T)
    {k : ℕ} (hk : 20282 ≤ k) : Nat.card (MulAut T) ≤ workScale d ^ k :=
  (automorphisms_le_power main hk).trans (Nat.pow_le_pow_left
    (ht.card.trans (factorial_le_work d)) _)

theorem factor_automorphisms (main : GI.CFSG.Factors) (ht : EmbedsSym d T) :
    Nat.card (MulAut T) ≤ workScale d ^ 20282 :=
  factor_automorphisms_of_le main ht le_rfl

end GI.Enumeration.Local
