module

public import GITheory.FPT.Classification
public import GITheory.FPT.Ledger
public import GITheory.FPT.Outer
public import GITheory.Vector.Source.Transitive.Two
public import GITheory.Group.Height.Outer.Order.Classified

@[expose] public section

/-!
# Polynomial transitive bounds from explicit classification

The explicit models supply a polynomial bound on the outer order.
The exponent here is twice that bound's exponent for each transitive
source. No separate outer solvability premise is needed.
-/

namespace GI.Vector.Source

open Simple Function

variable {G : Type*} [Group G] {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {ι : Type} [Fintype ι] {T : ι → Type} [∀ i, Group (T i)] [∀ i, Finite (T i)]
    [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]

theorem transitive_classified (main : GI.CFSG.Factors)
    (π : G →* Equiv.Perm X) (hπ : Injective π) (ht : ∀ x y, ∃ g, π g x = y)
    (f : G →* ∀ i, T i) (hf : Surjective f) :
    ∏ i, minIndex (T i) ≤ Nat.card X ^ (2*GI.CFSG.Scale.outerPower) :=
  transitive_of_order GI.CFSG.Scale.outerPower_pos main.outer_order π hπ ht f hf

theorem transitive_image_classified (main : GI.CFSG.Factors)
    (π : G →* Equiv.Perm X) (ht : ∀ x y, ∃ g, π g x = y)
    (f : G →* ∀ i, T i) (hf : Surjective f) (hk : π.ker ≤ f.ker) :
    ∏ i, minIndex (T i) ≤ Nat.card X ^ (2*GI.CFSG.Scale.outerPower) :=
  transitive_image GI.CFSG.Scale.outerPower_pos (.of_order main.outer_order) π ht f hf hk

theorem two_transitive_classified (main : GI.CFSG.Factors)
    (π₁ : G →* Equiv.Perm X) (π₂ : G →* Equiv.Perm Y)
    (ht₁ : ∀ x y, ∃ g, π₁ g x = y) (ht₂ : ∀ x y, ∃ g, π₂ g x = y)
    (f : G →* ∀ i, T i) (hf : Surjective f) (hk : π₁.ker ⊓ π₂.ker ≤ f.ker) :
    ∏ i, minIndex (T i) ≤ Nat.card X ^ (2*GI.CFSG.Scale.outerPower) * Nat.card Y ^ (2*GI.CFSG.Scale.outerPower) :=
  two_transitive_of_order GI.CFSG.Scale.outerPower_pos main.outer_order π₁ π₂ ht₁ ht₂ f hf hk

end GI.Vector.Source
