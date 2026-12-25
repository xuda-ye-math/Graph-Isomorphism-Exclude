module

public import GITheory.Group.Simple.BlockAction

@[expose] public section

/-!
# Both sides of a nontrivial block decomposition have at most half the degree
-/

namespace GI.RightAction.Transitive

variable {G X : Type*} [Group G] [Finite X] {ρ : RightAction G X} {r : Setoid X}
    (ht : ρ.Transitive) (hr : ρ.Invariant r)

include ht hr

theorem block_product (i : Quotient r) :
    Nat.card (Quotient r) * Nat.card (Block i) = Nat.card X := by
  let _ := Fintype.ofFinite (Quotient r)
  calc
    _ = ∑ _ : Quotient r, Nat.card (Block i) := by
      simp
    _ = ∑ j : Quotient r, Nat.card (Block j) :=
      Finset.sum_congr rfl fun j _ => ht.equal_blocks hr i j
    _ = Nat.card X := by
      rw [← Nat.card_sigma]
      exact Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk r))

theorem half_blocks (hb : r ≠ ⊥) (hu : r ≠ ⊤) (i : Quotient r) :
    2 * Nat.card (Quotient r) ≤ Nat.card X ∧ 2 * Nat.card (Block i) ≤ Nat.card X := by
  have hn := ht.block_product hr i
  have h1 := blocks_smaller hb
  have h2 := block_smaller hu i
  have hq : 2 ≤ Nat.card (Quotient r) := by
    by_contra! hc
    have := Nat.mul_le_mul_right (Nat.card (Block i)) (show Nat.card (Quotient r) ≤ 1 by omega)
    omega
  have hi : 2 ≤ Nat.card (Block i) := by
    by_contra! hc
    have := Nat.mul_le_mul_left (Nat.card (Quotient r)) (show Nat.card (Block i) ≤ 1 by omega)
    omega
  exact ⟨(Nat.mul_le_mul_right _ hi).trans (by rw [Nat.mul_comm,hn]),
    (Nat.mul_le_mul_right _ hq).trans hn.le⟩

end GI.RightAction.Transitive
