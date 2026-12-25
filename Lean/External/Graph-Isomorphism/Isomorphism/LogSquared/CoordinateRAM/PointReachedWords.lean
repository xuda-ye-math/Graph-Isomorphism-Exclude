module

public import Isomorphism.LogSquared.CoordinateRAM.PointReachedRow

@[expose] public section

/-! # Assemble the projected candidate from the span word and the product word -/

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

variable {r : α → ℕ} [∀ i, Fintype (x i).I] {d : ∀ i, (x i).BranchPlan (r i)}
    (u : ∀ i, Stored (d i)) (l : ∀ i, Reached (d i))

structure Parts (Γ : Formula.Context α) : Prop where
  span : Word Γ (fun i => Solvable.reply (l i).batchAct ((l i).spanAnswer (u i)))
  pair : Word Γ (fun i => Solvable.reply ((l i).pairs (u i)) ((l i).pairAnswer (u i)))

theorem projected (h : Lengths Γ x)
    (w : Word Γ (fun i => Pullback.coset (x i).stabilizerAction (l i).q))
    (s : Parts u l Γ) : Word Γ (fun i => Solvable.reply (x i).fullAction ((l i).image (u i))) := by
  have q := (Pullback.parts (fun i => (x i).stabilizerAction) (fun i => (l i).q) h.total w).2
  have b := Pullback.content (fun i => (l i).batchAct) (fun i => (l i).spanAnswer (u i))
    h.total s.span
  have t := (Pullback.parts (fun i => (l i).batchAct)
    (fun i => ((l i).spanAnswer (u i)).getD ⟨[],1⟩) h.total b).2
  have m : Scan.Table Γ (fun i => (x i).fullAction ((l i).adjustment (u i))) := by
    apply Word.congr (t.mul q h.total)
    intro i
    dsimp only [Reached.adjustment,shiftBy]
    rw [map_mul]
    rfl
  exact (Adjusted.shift_word false h.total m s.pair).congr fun i => (l i).translated (u i)

end BranchPlan

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
