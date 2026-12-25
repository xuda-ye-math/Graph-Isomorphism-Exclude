module

public import Isomorphism.LogSquared.CoordinateRAM.PointLockMatrix
public import Isomorphism.LogSquared.CoordinateRAM.PointPairBlock

@[expose] public section

/-! # Carry the pairing to the original heavy site -/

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

open GI.Position.Equalizer GI.Position.Batches.Mixed
open GI.RAM.Quartic

variable (v : Branch)

theorem row_pair (r : v.z.Row) (e : v.z.tag r = 0)
    (h : Cutoff.threshold v.z.N.action.weight ≤
      v.z.R.widthByType v.z.c v.z.main v.z.O v.D
        ((v.z.R.layout v.z.c v.z.main v.z.O v.D).color r)) :
    pairAtRow v.z.R v.z.c v.z.main v.z.O v.D r =
      selectedPair v.z.C (v.z.O.embed (v.z.O.kind (v.z.origin r))) := by
  cases r with
  | inl x =>
    dsimp only [Input.origin,Sum.elim]
    exact pair_row_at v.z.R v.z.c v.z.main v.z.O v.D x h
  | inr z =>
    dsimp only [Input.tag,Sum.elim] at e
    exact absurd e (Nat.succ_ne_zero _)

theorem site_pair (j : v.HeavySite) :
    chartPair (v.board.localChart j) =
      selectedPair v.z.C (v.z.O.embed (v.z.O.kind (v.sourceAt j))) := by
  have t := v.row_pair j.val (v.isMarked j).1 (v.cutoff j)
  dsimp only [PointBoard.localChart,board,atlas,pairAtRow,sourceAt] at t ⊢
  with_reducible_and_instances exact t

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
