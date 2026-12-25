module

public import GITheory.Group.Height.Outer.Order.Unitary
public import GITheory.Group.Height.Outer.Order.Quad
public import GITheory.Group.Height.Outer.Order.Reduction
public import GITheory.Group.Height.Outer.Orthogonal.Field.Large

@[expose] public section

/-!
# Polynomial outer order from explicit classification

The exceptional exponent is the product of the exponents in the order
and generator estimates. Rounding it up to a power of two absorbs the
classical and alternating estimates. The sole classification input is
the stated exhaustion by the explicit models.
-/

namespace GI.Simple

open GI.Height.OuterBudget

universe u v

variable {T : Type u} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] {d : ℕ}

omit [Group.IsPerfect T] in
private theorem raise_outer {a b : ℕ} (hd : EmbedsSym d T) (h : Nat.card (Outer T) ≤ d^a)
    (hab : a ≤ b) : Nat.card (Outer T) ≤ d^b :=
  h.trans (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) hd.two_le) hab)

theorem ProjectiveOrthogonal.outer (h : ProjectiveOrthogonal.{u,v} T) (hd : EmbedsSym d T) :
    Nat.card (Outer T) ≤ d^(72*(2+2*128)) := by
  rcases h.bound_or_cover hd with hs|⟨F,Z,_,_,_,_,_,R,q,hr,hn,hq,hk⟩
  · exact hs
  exact raise_outer hd (Quad.outer_degree_of_semilinear hr q hq hk
    (Quad.semilinear_large hr q hq hk hn) hd) (by decide)

theorem ClassicalFamily.outer (h : ClassicalFamily T) (hd : EmbedsSym d T) :
    Nat.card (Outer T) ≤ d^(72*(2+2*128)) := by
  rcases h with hl|hs|hu|ho
  · exact raise_outer hd (hl.outer hd) (by decide)
  · exact raise_outer hd (hs.outer hd) (by decide)
  · exact raise_outer hd (hu.outer hd) (by decide)
  exact ho.outer hd

theorem ExplicitClassification.outer_order (main : ExplicitClassification.{u}) :
    OuterOrder.{u} (2^34) := by
  intro S _ _ _ _ n hn
  rcases main S with ha|hc|he
  · have h : Nat.card (Outer S) ≤ n^1 := by rw [ha.outer_card,pow_one]; exact hn.two_le
    exact raise_outer hn h (by decide)
  · exact raise_outer hn (hc.outer hn) (by decide)
  exact raise_outer hn (he.outer hn) (by decide)

end GI.Simple
