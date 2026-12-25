module

public import GITheory.Group.Height.Outer.Wilson.Recognition
public import GITheory.Group.Height.Outer.Wilson.Kernel.Height
public import GITheory.Group.Height.Outer.Wilson.Cover.Standard

@[expose] public section

/-!
# The large Ree outer budget via a solvable kernel

The normalized automorphism group acts on at most sixteen relative
root groups. The kernel has derived length at most three. An elementary
permutation bound handles the quotient. The intermediate subgroup
and central quotient in the family definition are then discharged by
perfectness and triviality of the center above the smallest field.
-/

namespace GI.Wilson

open GI.Height.OuterBudget

variable {F : Type} [Field F] [CharP F 2] [Finite F] {τ : F ≃+* F}

theorem low (hτ : Twist τ) (hq : 4 ≤ Nat.card F) :
    letI := finite (group τ)
    Low (group τ) := by
  let _ := finite (group τ)
  exact (rootData hτ).low_pair (fun i => i.val < 8)
    (positive_side hτ hq) (negative_side hτ hq) (roots_generate hτ)
    (opposite_preserved hτ hq) (pair_onto hτ) (by rw [Nat.card_fin]; decide)

end GI.Wilson

namespace GI.Height.OuterBudget

open GI.Simple

theorem Low.of_largeRee {T : Type} [Group T] [Finite T] (h : LargeRee.{0,0} T) : Low T := by
  apply h.low_of_standard
  intro F _ _ _ τ hτ hq
  exact ⟨Wilson.trivial_center hτ hq,Wilson.low hτ hq⟩

end GI.Height.OuterBudget
