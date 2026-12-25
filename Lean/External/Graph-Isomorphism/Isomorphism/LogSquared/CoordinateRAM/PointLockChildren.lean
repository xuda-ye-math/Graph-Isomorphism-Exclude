module

public import Isomorphism.LogSquared.CoordinateRAM.PointLockInterface

@[expose] public section

/-! # Read all row operations once the requested light answers are available -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq

open GI.RAM.ShortRead
namespace BranchPlan

open GI.LogSquared.Positions.Mixed

variable {r : α → ℕ} [∀ i, Fintype (x i).I] {d : ∀ i, (x i).BranchPlan (r i)}
    {u : ∀ i, Stored (d i)} {l : ∀ i, Reached (d i)}
    (b : ∀ i, (l i).Hit (u i))

open PrefixRead


open Reached

def LightAnswers (Γ : Formula.Context α) : Prop :=
  ∀ m, FrameWord Γ (decks b) m → Fit (decks b) m →
    ∀ j, EligibleMark Γ (decks b) j →
    ∀ w, MoveWord Γ (decks b) w → (∀ i, w i ∈ (decks b i).D.reps (m i) (j i)) →
    Word Γ (fun i => Solvable.reply (decks b i).right ((b i).light ((m i,j i),w i)))

variable (u : ∀ i, Stored (d i))

def ReadChildren (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ p : ∀ i, Reached (d (e i)), Visible p Δ →
    ∀ v : ∀ i, (p i).Hit (u (e i)), Aligned v Δ → LightAnswers v Δ

theorem rowsFromChildren (h : Names Γ x) (s : Sizes Γ x) (t : FixedLetters Γ x)
    (children : ReadChildren u Γ) : ReadRows u Γ := by
  intro β Δ e inc p hp v hv
  refine ⟨?_,children inc p hp v hv⟩
  intro m hm _ j hj
  exact checkedRows v (t.pull inc) (h.pull inc) (s.pull inc) m hm j hj

end BranchPlan

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
