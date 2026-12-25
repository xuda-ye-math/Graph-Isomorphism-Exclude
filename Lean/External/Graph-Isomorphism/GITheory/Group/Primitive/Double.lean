module

public import GITheory.Group.Primitive.Deletion

@[expose] public section

/-!
# An elementary exponential order bound in the doubly transitive case
-/

namespace GI.Primitive

open Equiv

variable {X : Type*} [Fintype X] [DecidableEq X] {H : Subgroup (Perm X)}

theorem double_order [Nontrivial X] (hd : Double H) (hna : ¬ alternatingGroup X ≤ H) :
    Nat.card H ≤ 2^(97 * Fintype.card X) := by
  classical
  obtain ⟨S, hs, hmin⟩ := (Set.toFinite {S | Good H S}).exists_minimal ⟨_, Good.univ hd⟩
  change Good H S at hs
  obtain ⟨x,_,_⟩ := @exists_pair_ne S hs.pair
  have hi := restrict_injective hd hna hs.extend ⟨x.val,x.property⟩
  have hl : Nat.card (setwise H S) ≤ 2^(96 * Fintype.card S) := by
    by_cases hn : 2 < Fintype.card S
    · exact order_double_normalizer (restrict H S) hi hs.double
        (hs.not_triple (fun _ ht hle => hmin ht hle) hn) restrict_respects
    · refine (Nat.card_le_card_of_injective (restrict H S) hi).trans ?_
      rw [Nat.card_perm, Nat.card_eq_fintype_card, pow_mul]
      exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)
  refine (setwise_bound H S).trans ((Nat.mul_le_mul_left _ hl).trans ?_)
  have hc : Fintype.card S ≤ Fintype.card X := Fintype.card_subtype_le _
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end GI.Primitive
