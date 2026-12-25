module

public import GIReduce.LogSquared.Tables.TupleSearch

@[expose] public section

/-!
# A lower bound on the common fixer certifies both search cutoffs

The injected collection need not be a subgroup. In particular, products
of upper, diagonal and lower elements can be counted directly.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Residual
open GI.Tables GI.LogSquared.Models GI.LogSquared.Classical.Twist.Data

variable {T X : Type} [Group T] [DecidableEq X] {n B E m : ℕ}
    (D : Listing T) (τ : RightAction T (Fin n)) (i : Fin n) (σ : RightAction T X)

theorem good_of_count [Finite T] (xs : List X) (v : ℕ)
    (hv : v ≤ Nat.card (last τ i σ xs).group)
    (hb : Nat.card (fixed σ xs).group ≤ B*v) (he : Nat.card T ≤ E*v) :
    Good τ i σ xs B E := by
  let S := (fixed σ xs).group
  let K := (last τ i σ xs).group
  have hh : K ≤ S := inside τ i σ xs
  have hh' := Subgroup.relIndex_mul_card K S
  rw [inf_eq_left.mpr hh] at hh'
  exact ⟨Nat.le_of_mul_le_mul_right
    (hh'.le.trans (hb.trans (Nat.mul_le_mul_left _ hv))) Nat.card_pos,
    Nat.le_of_mul_le_mul_right
    (K.index_mul_card.le.trans (he.trans (Nat.mul_le_mul_left _ hv))) Nat.card_pos⟩

theorem good_of_product [Finite T] (xs : List X) {P : Type} (φ : P → T)
    (hi : Function.Injective φ) (hs : ∀ y, φ y ∈ (fixed σ xs).group)
    (ht : ∀ y, φ y ∈ τ.stabilizer i)
    (hb : Nat.card (fixed σ xs).group ≤ B * Nat.card P) (he : Nat.card T ≤ E * Nat.card P) :
    Good τ i σ xs B E := by
  have hin := Nat.card_le_card_of_injective
    (fun y => (⟨φ y,hs y,ht y⟩ : (last τ i σ xs).group))
    (fun _ _ h => hi (congrArg Subtype.val h))
  exact good_of_count τ i σ xs _ hin hb he

end GI.LogSquared.Star.Residual
