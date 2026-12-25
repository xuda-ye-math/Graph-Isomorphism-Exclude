module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixSites

@[expose] public section

/-! # The concrete hit requires only the ordered frame enumeration and field readers -/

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

abbrev decks (i : α) := (b i).deck

def ReadFields (Γ : Formula.Context α) : Prop :=
  Archive.Visible Γ (fun i => (decks b i).frame) (fun i => (decks b i).D.frames) ∧
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e → Commands Δ (decks b ∘ e)

theorem liveDecks (h : Names Γ x) (cap : JobTape.HasRoom Γ x) (width : Num Γ r)
    (v : ReadFields b Γ) :
    PrefixRead.Input Γ (decks b) where
  sound i := (b i).deckSound
  service := prefixService u l h.toLengths cap
  depth := (Num.const Γ 4).mul width
  empty := Word.const Γ (Roster.codec.put ([],[]))
  frames := v.1
  indices := h.heavyRanks
  access := v.2

theorem prefixOfFields (h : Names Γ x) (cap : JobTape.HasRoom Γ x) (width : Num Γ r)
    (v : ReadFields b Γ) : PrefixInputs b Γ := by
  have input := liveDecks b h cap width v
  exact ⟨input.ready,input.activeCells⟩

end BranchPlan

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
