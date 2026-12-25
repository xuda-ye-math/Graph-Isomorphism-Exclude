module

public import Isomorphism.LogSquared.CoordinateRAM.PointLookup

@[expose] public section

/-! # Use the selected slot and tag at any numbered site -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open RowPoints
open scoped _root_.Classical

namespace PositionTape


namespace Branch
variable {b : α → Branch}

def Selected (Γ : Formula.Context α) (b : α → Branch) :=
  Positions Γ (fun i => (b i).z)

namespace Selected
variable (h : Selected Γ b)
include h

theorem count : Num Γ (fun i => (b i).board.positions.length) := by
  dsimp only [PointBoard.positions, board, atlas]
  exact Positions.count (z := fun i => (b i).z) h

theorem read (k : ∀ i, (b i).board.Site) (hk : Num Γ (fun i => (k i).val)) :
    Site Γ (fun i => (b i).z) (fun i => (b i).position (k i)) :=
  Positions.get (z := fun i => (b i).z) h k hk

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Selected Δ (fun i => b (e i)) :=
  Positions.pull (z := fun i => (b i).z) h inc

theorem lengths (size : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ r : ∀ i, (b (e i)).z.Row, Site Δ (fun i => (b (e i)).z) r →
    Num Δ (fun i => (b (e i)).sizeAt (r i))) :
    PointBoard.Lengths Γ (fun i => (b i).board) where
  count := h.count
  spans inc k hk := (size inc _ ((h.pull inc).read k hk)).congr fun i =>
    ((b _).span_size (k i)).symm

end Selected

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
