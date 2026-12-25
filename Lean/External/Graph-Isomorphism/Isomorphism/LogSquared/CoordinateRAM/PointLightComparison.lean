module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightColors

@[expose] public section

/-! # Recover all color comparisons on a concrete branch -/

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


open GI.RAM.Quartic
open GI.Position.Equalizer
namespace Branch
variable {b : α → Branch}


open PointBoard.CutRow

set_option maxHeartbeats 620000 in
theorem allColors (s : Selected Γ b) (c : Colors Γ (fun i => (b i).board))
    (tracks : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      Tracks Δ (fun i => b (e i))) : SameColors Γ (fun i => (b i).board) := by
  apply compare_all c
  intro β Δ e inc j k hj hk nj nk
  let row := fun (v : ∀ i, (b (e i)).board.Place) i =>
    (b (e i)).position ((b (e i)).board.siteAt (v i))
  have a := s.pull inc
  have q := same_block (b := fun i => b (e i)) (tracks inc) (row j) (row k)
    (a.read (fun i => (b (e i)).board.siteAt (j i)) hj)
    (a.read (fun i => (b (e i)).board.siteAt (k i)) hk)
    (fun i => not_not.mp (fun nz => nj i (((b (e i)).letter_tag (row j i)).mpr nz)))
    (fun i => not_not.mp (fun nz => nk i (((b (e i)).letter_tag (row k i)).mpr nz)))
  exact q.congr fun _ => rfl

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
