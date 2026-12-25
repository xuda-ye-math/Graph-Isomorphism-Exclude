module

public import GITheory.Group.Primitive.Double
public import GITheory.Group.Primitive.Diameter

@[expose] public section

/-!
# Exponential order of primitive permutation groups

For a primitive group missing the alternating group the order is at
most 2^(97n). For the non-doubly transitive case the fourth-root bound
on pair distances gives a small base. The doubly transitive case uses
the smallest remaining set and the normalizer of its triple orbits.
-/

namespace GI

open Equiv

namespace Primitive

variable {X : Type*} [Fintype X] {H : Subgroup (Perm X)}

theorem order_nondouble (hp : (action H).Primitive) (hd : ¬ Double H)
    (hn : 2^96 < Fintype.card X) : Nat.card H ≤ 2^(2 * Fintype.card X) := by
  let R := fun u v x y => x = y ∧ ¬ same H x u v
  have hm (u v : X) (huv : u ≠ v) : Many (R u v) :=
    many_diagonal (P := fun w => ¬ same H w u v)
      (trials_bound hn (fourth_root hp hd huv)) (fun _ h => ⟨rfl,h⟩)
  apply order_of_many (fun g : H => g.val) Subtype.val_injective R hm
  intro g h u v x y hw hx _ hu
  apply hw.2
  exact ⟨h⁻¹ * g, h.val.symm_apply_eq.mpr hx, h.val.symm_apply_eq.mpr hu⟩

theorem order [DecidableEq X] (hp : (action H).Primitive) (hna : ¬ alternatingGroup X ≤ H) :
    Nat.card H ≤ 2^(97 * Fintype.card X) := by
  have := hp.nontrivial
  by_cases hd : Double H
  · exact double_order hd hna
  by_cases hn : 2^96 < Fintype.card X
  · exact (order_nondouble hp hd hn).trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine (Subgroup.card_le_card_group H).trans ?_
  rw [Nat.card_perm, Nat.card_eq_fintype_card, pow_mul]
  exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)

end Primitive

theorem RightAction.primitive_order {G X : Type*} [Group G] [Fintype X] [DecidableEq X]
    (ρ : RightAction G X) (hp : ρ.Primitive) (hna : ¬ alternatingGroup X ≤ ρ.toPerm.range) :
    Nat.card ρ.toPerm.range ≤ 2^(97 * Nat.card X) := by
  rw [Nat.card_eq_fintype_card (α := X)]
  exact Primitive.order (Primitive.primitive_range ρ hp) hna

end GI
