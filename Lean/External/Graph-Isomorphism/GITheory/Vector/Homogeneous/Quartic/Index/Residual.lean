module

public import GITheory.Abelian.Heavy.Normalizer.Residual
public import GITheory.Group.Primitive.Quartic.Simple

@[expose] public section

/-!
# The radical-free contribution to a cyclic index

Each simple coordinate embeds in the ambient symmetric group of degree
`d`. Charge its automorphisms the quadratic exponent already used for
primitive actions. Permuting at most `r` coordinates contributes at most
another `r²` binary digits, including the empty family.
-/

namespace GI.Quartic

open GI.RadicalFree

variable {d r : ℕ} {Q : Type} [Group Q]

theorem coordinate_automorphisms (P : ∀ M : minima Q, Power M) (hg : GammaHat d Q)
    (i : Index P) :
    Nat.card (MulAut (simpleType P i)) ≤ 2^(9409*d^2) := by
  have hs : IsSection Q (simpleType P i) :=
    IsSection.of_maps (component P i) (component_injective P i)
      (MonoidHom.id _) Function.surjective_id
  exact simple_automorphisms (hg.2 _ hs)

theorem residual_order [Finite Q] [Fintype (minima Q)]
    (hr : RadicalFree Q) (P : ∀ M : minima Q, Power M)
    (hg : GammaHat d Q) (ht : Nat.card (Index P) ≤ r) :
    Nat.card Q ≤ 2^((9409*d^2+r)*r) := by
  apply (Abelian.Heavy.Normalizer.residual_order hr P).trans
  rw [Nat.add_mul,Nat.pow_add]
  apply Nat.mul_le_mul
  · refine (Finset.prod_le_prod (fun i _ => coordinate_automorphisms P hg i)).trans ?_
    rw [Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card,← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ht)
  rw [Nat.card_perm,Nat.pow_mul]
  exact (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left
    (ht.trans Nat.lt_two_pow_self.le) _).trans (Nat.pow_le_pow_right (by positivity) ht))

end GI.Quartic
