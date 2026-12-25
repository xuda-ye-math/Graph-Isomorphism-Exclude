module

public import GITheory.Position.Build.Forest

@[expose] public section

/-!
# Residual nonabelian order for an arbitrary action on positions

The only primitive-order input concerns degrees above 2^100. The
local actions need no compatibility of orders between distinct slots.
All supports, kernels and compositions are taken in the given group.
-/

noncomputable section
namespace GI.Position.LocalAction

universe u v

variable {S : Type u} {X : Type v} [Group S] [Finite S] [Fintype X]
    {D : Slots S X} (R : LocalAction.{u,v,v} D) {t : ℕ}

def plan (hprim : PrimitiveOrder.{u,v} (Fintype.card X))
    (hl : ∀ x, Nat.card (R.atSlot x).Q ≤ 2^t) : Plan R t :=
  ⟨fun P => Classical.choice (Node.exists_at hprim t hl P)⟩

theorem residual (hprim : PrimitiveOrder.{u,v} (Fintype.card X))
    (ht : 0 < t) (h : Fintype.card X ≤ 2^t) (hl : ∀ x, Nat.card (R.atSlot x).Q ≤ 2^t)
    (c : CompositionChain (S ⧸ D.kernel t)) :
    c.beta ≤ 2^(245*Fintype.card X) := by
  let H := R.plan hprim hl
  exact H.forest.residual R H.allows H.prices ht h c

theorem residual_log (hprim : PrimitiveOrder.{u,v} (Fintype.card X))
    (ht : 0 < t) (h : Fintype.card X ≤ 2^t) (hl : ∀ x, Nat.card (R.atSlot x).Q ≤ 2^t)
    (c : CompositionChain (S ⧸ D.kernel t)) :
    Real.logb 2 c.beta ≤ 245 * (Fintype.card X : ℝ) := by
  let H := R.plan hprim hl
  exact H.forest.residual_log R H.allows H.prices ht h c

theorem residual_small (hX : Fintype.card X ≤ 2^100)
    (ht : 0 < t) (h : Fintype.card X ≤ 2^t) (hl : ∀ x, Nat.card (R.atSlot x).Q ≤ 2^t)
    (c : CompositionChain (S ⧸ D.kernel t)) :
    c.beta ≤ 2^(245*Fintype.card X) :=
  R.residual (primitive_small hX) ht h hl c

end GI.Position.LocalAction
