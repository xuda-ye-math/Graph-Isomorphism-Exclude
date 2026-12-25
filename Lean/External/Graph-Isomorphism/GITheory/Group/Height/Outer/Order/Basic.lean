module

public import GITheory.Group.Semisimple.Exceptions

@[expose] public section

/-!
# Outer orders as a function of permutation degree

The order of the full outer group bounds the solvable subgroup orders
in the linear section estimate.
-/

namespace GI.Simple

universe u

def OuterOrder (c : ℕ) : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
    ∀ d : ℕ, EmbedsSym d T → Nat.card (Outer T) ≤ d^c

theorem OuterOrder.degree {c : ℕ} (h : OuterOrder.{u} c) : OuterDegree.{u} (2+c) := by
  intro T _ _ _ _ d hd
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hd.two_le 2)
    ((outerMax_order T).trans (h T d hd))

end GI.Simple
