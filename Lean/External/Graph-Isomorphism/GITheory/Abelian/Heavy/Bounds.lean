module

public import GITheory.Group.Height.Mass
public import GITheory.Group.Abelian.Order

@[expose] public section

/-!
# Inputs to the characteristic perfect subgroup alternative

The threshold D is the order of the underlying vector space in the
linear application. The uniform budget B controls the induced actions
and the product of all abelian composition factor orders.
-/

namespace GI.Abelian.Heavy

open GI.Height Subgroup

structure Bounds (K : Type) [Group K] [Finite K] (D B : ℕ) : Prop where
  small : ∀ (N : Subgroup K) [N.Normal], Nat.card N ≤ D →
    mass (K ⧸ centralizer (N : Set K)) ≤ B
  large : ∀ (N : Subgroup K) [N.Normal], D < Nat.card N → mass (K ⧸ N) ≤ B
  abelian : abelianOrder K ≤ 2^B

end GI.Abelian.Heavy
