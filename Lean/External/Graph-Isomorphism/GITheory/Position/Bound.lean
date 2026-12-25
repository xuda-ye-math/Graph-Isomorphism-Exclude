module

public import GITheory.Position.Solvable
public import GITheory.Group.Primitive.Order

@[expose] public section

/-!
# Residual bounds without a primitive group hypothesis

The elementary estimate for primitive images missing the alternating
group is uniform in the degree and fits the budget of each ordinary node.
The input group need not act faithfully. A small support is defined using
the position action and all the corresponding local maps.
-/

namespace GI.Position

universe u v

theorem primitive_all (m : ℕ) : PrimitiveOrder.{u,v} m := by
  intro G _ _ X _ _ ρ hp _ _ hna
  exact (ρ.primitive_order hp hna).trans (Nat.pow_le_pow_right (by decide) (by omega))

variable {S : Type u} [Group S] [Finite S] {X : Type v} [Fintype X]

theorem LocalAction.residual_bound {D : Slots S X} (R : LocalAction.{u,v,v} D)
    {t : ℕ} (ht : 0 < t) (hx : Fintype.card X ≤ 2^t)
    (hl : ∀ x, Nat.card (R.atSlot x).Q ≤ 2^t)
    (c : CompositionChain (S ⧸ D.kernel t)) :
    c.beta ≤ 2^(245 * Fintype.card X) :=
  R.residual (primitive_all _) ht hx hl c

namespace WreathAction

variable {G : Type v} [Group G] (f : S →* Wreath G X) {t : ℕ}

theorem residual_bound (ht : 0 < t) (hx : Fintype.card X ≤ 2^t)
    (hl : ∀ x, Nat.card (localMap f x).range ≤ 2^t)
    (c : CompositionChain (S ⧸ (slots f).kernel t)) :
    c.beta ≤ 2^(245 * Fintype.card X) :=
  residual f (primitive_all _) ht hx hl c

theorem solvable_bound (ht : 0 < t) (hx : Fintype.card X ≤ 2^t)
    (hl : ∀ x, Nat.card (localMap f x).range ≤ 2^t) :
    let K := (slots f).kernel t
    ∃ L : Subgroup S, K ≤ L ∧ Group.IsSolvable (L ⧸ K.subgroupOf L) ∧
      L.index ≤ 2^(245 * Fintype.card X) :=
  solvable f (primitive_all _) ht hx hl

end WreathAction
end GI.Position
