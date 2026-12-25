module

public import GITheory.Group.Height.Outer.Order.Basic
public import GITheory.Group.Height.Proper.RootBound
public import GITheory.Group.Classification.Explicit

@[expose] public section

/-!
# Outer orders for bounded roots and natural alternating groups

A bounded root controls both the order in the faithful permutation
degree and the number of generators. Raising the first bound to the
second gives a polynomial even for the full automorphism group.
-/

namespace GI.Simple

universe u v

variable {T : Type u} [Group T] [Finite T] {b d : ℕ}

theorem outer_card_le_aut (T : Type*) [Group T] [Finite T] :
    Nat.card (Outer T) ≤ Nat.card (MulAut T) :=
  Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective (inner T))

theorem outer_card_of_small [Nontrivial T] (h : Nat.card T ≤ 2^b) (hd : EmbedsSym d T) :
    Nat.card (Outer T) ≤ d^(b^2) :=
  (outer_card_le_aut T).trans ((aut_square h).trans (Nat.pow_le_pow_left hd.two_le _))

omit [Finite T] in
theorem NaturalAlternating.outer_card (h : NaturalAlternating T) : Nat.card (Outer T) = 2 := by
  obtain ⟨n,hn,⟨e⟩⟩ := h
  exact (Nat.card_congr (outerCongr e).toEquiv).trans
    (alternating_outer_card (by rwa [Nat.card_fin]))

variable [IsSimpleGroup T]

theorem BoundedRoot.outer (h : BoundedRoot.{u,v} T b) (hd : EmbedsSym d T) :
    Nat.card (Outer T) ≤ d^((2*b)*(2+2*b)) := by
  rw [pow_mul]
  exact (outer_card_le_aut T).trans
    (h.aut_power.trans (Nat.pow_le_pow_left (h.order hd) _))

theorem ExceptionalModel.outer (h : ExceptionalModel T) (hd : EmbedsSym d T) :
    Nat.card (Outer T) ≤ d^((2*248^2)*(2+2*248^2)) :=
  h.bounded.outer hd

end GI.Simple
