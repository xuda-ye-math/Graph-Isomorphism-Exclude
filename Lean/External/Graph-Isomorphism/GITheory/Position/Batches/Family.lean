module

public import GITheory.Position.Batches.Perfect
public import GITheory.Position.Batches.Positions

@[expose] public section

/-!
# A covering family of relaxed cells

The ambient group H may be larger than the actual group. The complement
subgroups move by conjugation with the batch and their lifts commute
with the elements supported inside the batch. A cell records precisely
the batch image, span transport, and a possible extra source unit.
-/

namespace GI.Position.Batches

open Module

universe u v

variable {F V C : Type*} {H : Type u} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {G X : Type v} [Group G] [DecidableEq X]

structure Family (D : Context F H V C) (w : H →* Wreath G X) (t : ℕ) where
  batches : Set (Finset X)
  covers : ∀ I : Finset X, I.Nonempty → I.card ≤ t → ∃ B ∈ batches, I ⊆ B
  Y : Finset X → Subgroup H
  carry : ∀ B g h, h ∈ Y B → g⁻¹*h*g ∈ Y ((subsets w).act B g)
  commutes : ∀ B ∈ batches, D.Commutes (Y B) (withinBatch w B)
  scheme : Scheme := .full

namespace Family

variable {D : Context F H V C} {w : H →* Wreath G X} {t : ℕ}
    (A : Family D w t) (x y : V)

def withBudget : Family D w t := {A with scheme := .budget}

abbrev space (B : Finset X) := D.orbitSpan (A.Y B) x

def source (B : Finset X) : A.space x B := ⟨x,D.source_mem _ x⟩

abbrev Choices := ∀ B : Finset X, D.Corrections (withinBatch w B) (A.space x B)

omit [DecidableEq X] in
theorem choices_exist : Nonempty (A.Choices x) := by
  classical
  exact ⟨fun B => Classical.choice (D.corrections_exist (withinBatch w B) (A.space x B))⟩

variable (E : A.Choices x) {L : Type*} [Group L] (η : L →* H)

def cell (B B' : Finset X) : Set L :=
  {g | (subsets w).act B (η g) = B' ∧
    D.entry ((E B).extraFor (trim w B) t A.scheme) (A.source x B) (A.space y B') y (η g)}

def relaxed : Set L :=
  {g | ∀ B ∈ A.batches, g ∈ A.cell x y E η B ((subsets w).act B (η g))}

theorem contains (g : L) (h : ∃ c : Cˣ, D.move (η g) c x = y) :
    g ∈ A.relaxed x y E η := by
  intro B _
  refine ⟨rfl,D.entry_exact _ (A.Y B) _ _ rfl _ _ (A.carry B (η g)) ?_ h⟩
  intro k hk
  have hm := A.carry _ (η g)⁻¹ k hk
  rwa [inv_inv,RightAction.act_inv] at hm

theorem common_cell {g z : L} (hg : g*z ∈ A.relaxed x y E η) (hz : z ∈ A.relaxed x y E η)
    {B : Finset X} (hb : B ∈ A.batches) (hi : η g ∈ withinBatch w B) :
    let R := (E B).extraFor (trim w B) t A.scheme
    let W := A.space y ((subsets w).act B (η z))
    D.entry R (A.source x B) W y (η g * η z) ∧ D.entry R (A.source x B) W y (η z) := by
  have h := (hg B hb).2
  rw [map_mul,RightAction.act_mul,within_fixed w B hi] at h
  exact ⟨h,(hz B hb).2⟩

end Family
end GI.Position.Batches
