module

public import GITheory.Group.Orthogonal.Projective

@[expose] public section

/-!
# The small orthogonal matrix models

Evaluating a lift on a basis needs at most thirty-six field entries in
dimension at most six. This covers every field of order at most sixteen
within the elementary small-group budget.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal

universe v

set_option exponentiation.threshold 1024 in
theorem small_field {F V : Type v} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [Finite V] {T : Type*} [Group T] (Q : QuadraticForm F V)
    (hn : Module.finrank F V ≤ 6) (hf : Nat.card F ≤ 16)
    (e : (omegaGroup Q ⧸ Subgroup.center _) ≃* T) : Nat.card T ≤ 2^1024 := by
  let _ : Finite (omegaGroup Q) := Finite.of_injective (fun g : omegaGroup Q => g.val.toFun)
    (fun _ _ he => Subtype.ext (LinearEquiv.ext (congrFun he)))
  let _ := Module.Finite.of_finite (R := F) (M := V)
  let p := QuotientGroup.mk' (Subgroup.center (omegaGroup Q))
  have ho := Simple.linear_order (fun g : omegaGroup Q => g.val.toLinearMap)
    (LinearEquiv.toLinearMap_injective.comp Subtype.val_injective) (e.toMonoidHom.comp p)
    (e.surjective.comp (QuotientGroup.mk'_surjective _))
  rw [Module.natCard_eq_pow_finrank (K := F) (V := V),← pow_mul] at ho
  refine ho.trans ((Nat.pow_le_pow_left hf _).trans ?_)
  rw [show (16 : ℕ) = 2^4 by decide,← pow_mul]
  have he : 4 * (Module.finrank F V * Module.finrank F V) ≤ 1024 :=
    (Nat.mul_le_mul_left 4 (Nat.mul_le_mul hn hn)).trans (by decide)
  exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) he

end GI.Height.OuterBudget.Quad
