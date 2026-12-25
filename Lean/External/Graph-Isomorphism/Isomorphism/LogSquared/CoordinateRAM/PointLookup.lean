module

public import Isomorphism.LogSquared.CoordinateRAM.PointBranch

@[expose] public section

/-! # Lift source indices through the joint generator list -/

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
variable (b : Branch)

abbrev position (k : b.board.Site) : b.z.Row := b.z.sites.get k

theorem length_eq : b.board.s.length = b.inside.length :=
  by dsimp only [board]; rw [List.length_map]

def generator (j : Fin b.board.s.length) :=
  b.inside.get (j.cast b.length_eq)

theorem lookup {A B : Type} (s : List A) (f : A → B) {n : ℕ} (h : n = s.length)
    (j : Fin n) :
    (s.map f).get (j.cast (h.trans (List.length_map f).symm)) =
      f (s.get (j.cast h)) := by
  simp only [List.get_eq_getElem,List.getElem_map,Fin.val_cast]

abbrev image := DFunLike.coe b.actual

theorem at_generator (j : Fin b.board.s.length) :
    (b.inside.map b.image).get
      (j.cast (b.length_eq.trans (List.length_map b.image).symm)) =
        b.image (b.inside.get (j.cast b.length_eq)) :=
  @lookup _ _ b.inside b.image b.board.s.length b.length_eq j

theorem fiber_size (k : b.board.Site) :
    b.board.span k = (fiber b.z.R b.z.c b.z.main b.z.O b.D (b.position k)).length := by
  dsimp only [PointBoard.span,PointBoard.locals,PointBoard.positions,position,
    Input.sites,board,atlas,RowPoints.fiber]

theorem fiber_value (c : b.board.Cell) :
    b.board.value c =
      RowPoints.atRow b.z.R b.z.c b.z.main b.z.O b.D (b.position c.1)
        (c.2.cast (b.fiber_size c.1)) := by
  dsimp only [PointBoard.value,PointBoard.axis,PointBoard.locals,PointBoard.positions,
    position,Input.sites,board,atlas,RowPoints.atRow,RowPoints.fiber,Fin.cast]

abbrev sizeAt (v : Branch) (r : v.z.Row) :=
  (fiber v.z.R v.z.c v.z.main v.z.O v.D r).length

theorem span_size (k : b.board.Site) :
    b.board.span k = b.sizeAt (b.position k) := by
  dsimp only [sizeAt,PointBoard.span,PointBoard.locals,PointBoard.positions,position,
    Input.sites,board,atlas,RowPoints.fiber]

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
