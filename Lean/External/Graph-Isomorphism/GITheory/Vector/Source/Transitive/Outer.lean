module

public import GITheory.Vector.Source.Transitive.Products
public import GITheory.Group.Height.Outer.Order.Basic

@[expose] public section

/-!
# Local bounds on simultaneous simple sections of outer groups

The transitive induction uses only the product of the minimal indices
of the factors of a single section. Solvability makes this product one.
A polynomial order bound also suffices, with its exponent recorded.
-/

namespace GI.Vector.Source

open Simple

def OuterSections (c : ℕ) : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S] [Group.IsPerfect S]
    {ι : Type} [Fintype ι] {T : ι → Type} [∀ i, Group (T i)] [∀ i, Finite (T i)]
    [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)],
      IsSection (Outer S) (∀ i, T i) → ∏ i, minIndex (T i) ≤ minIndex S ^ c

theorem OuterSections.of_order {c : ℕ} (h : OuterOrder.{0} c) : OuterSections c := by
  rintro S _ _ _ _ ι _ T _ _ _ _ ⟨K,f,hf⟩
  exact (product_le_card hf).trans
    (K.card_le_card_group.trans (h S _ (embeds_minIndex S)))

theorem OuterSections.of_solvable (h : OuterSolvable.{0}) : OuterSections 1 := by
  rintro S _ _ _ _ ι _ T _ _ _ _ ⟨K,f,hf⟩
  have := h S
  have : IsEmpty ι := ⟨fun i => Group.IsPerfect.not_isSolvable (T i)
    (Group.isSolvable_of_surjective (coord_surjective hf i))⟩
  rw [Fintype.prod_empty,pow_one]
  exact le_trans (by decide : 1 ≤ 2) two_le_minIndex

/-- A transitive action on the positions costs a square of their
number. There is still room for the index of one simple factor. -/
theorem position_cost (S : Type) [Group S] [Finite S] [IsSimpleGroup S] [Group.IsPerfect S]
    (u : ℕ) (hu : 1 ≤ u) : u^2 * minIndex S ≤ minIndex S ^ u := by
  induction u,hu using Nat.le_induction with
  | base => simp
  | succ u hu ih =>
    calc
      _ ≤ (u*2)^2 * minIndex S :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      _ = u^2 * minIndex S * 2^2 := by rw [mul_pow,mul_right_comm]
      _ ≤ minIndex S ^ u * minIndex S :=
        Nat.mul_le_mul ih ((by decide : 2^2 ≤ 5).trans five_le_minIndex)
      _ = _ := (pow_succ _ _).symm

end GI.Vector.Source
