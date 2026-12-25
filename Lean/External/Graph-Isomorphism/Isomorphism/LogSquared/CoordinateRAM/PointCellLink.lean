module

public import Isomorphism.LogSquared.CoordinateRAM.PointCellCases

@[expose] public section

/-! # Transfer an addressed chart product to the two raw row ranks -/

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

variable (v : Branch)
abbrev intoBoard (g : v.z.R.here v.z.c v.z.main v.z.O) : v.board.A.ambient := by
  with_reducible_and_instances exact v.actual g
abbrev rules (g : v.z.R.here v.z.c v.z.main v.z.O) (x y : v.board.Cell) (P : Prop) :=
  productCase v.z.R v.z.c v.z.main v.z.O v.D g
    (v.z.origin (v.position x.1)) (v.z.origin (v.position y.1))
    (v.z.tag (v.position x.1)) x.2.val y.2.val P

theorem transfer (g : v.z.R.here v.z.c v.z.main v.z.O) (x y : v.board.Cell)
    (h : v.board.follows (v.intoBoard g) x.1 y.1) :
    v.rules g x y (v.board.multiplies (v.intoBoard g) x y) := by
  have e : back v.z.R v.z.c v.z.main v.z.O v.D g (v.position x.1) =
      v.position y.1 := by
    unfold PointBoard.follows at h
    with_reducible_and_instances exact h
  have k := split_product v.z.R v.z.c v.z.main v.z.O v.D g (v.position x.1)
    (v.position y.1) (x.2.cast (v.fiber_size x.1)) (y.2.cast (v.fiber_size y.1)) e
  unfold PointBoard.multiplies
  rw [v.fiber_value,v.fiber_value]
  dsimp only [rules,Input.origin,Input.tag,root,RowPoints.number,Fin.val_cast,intoBoard,actual,PointBoard.axis,PointBoard.positions,board,atlas,position,Input.sites] at k ⊢
  with_reducible_and_instances exact k

theorem listed (j : Fin v.board.s.length) :
    v.board.s.get j = v.intoBoard (v.generator j) := by
  simp only [intoBoard,board,List.get_eq_getElem,List.getElem_map,generator,Fin.val_cast]

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
