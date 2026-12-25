module

public import Isomorphism.LogSquared.CoordinateRAM.PointRule
public import Isomorphism.LogSquared.CoordinateRAM.PointLookup

@[expose] public section

/-! # Relate a numbered chart generator to its original slot action -/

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
abbrev source (j : Fin v.board.s.length) := (v.generator j).val.val

theorem for_element (g : v.z.R.here v.z.c v.z.main v.z.O) (x y : v.z.Row) :
    Match (C := v.z.C) g.val.val (v.z.origin x) (v.z.origin y)
      (v.z.tag x) (v.z.tag y)
      ((v.z.R.actual v.z.c v.z.main v.z.O v.D g).val.outer⁻¹ x = y) := by
  have w := match_iff v.z.R v.z.c v.z.main v.z.O v.D g x y
  dsimp only [RowPoints.back,Input.origin,Input.tag,root,RowPoints.number] at w ⊢
  exact w

theorem read_axes (j : Fin v.board.s.length) (x y : v.z.Row) :
    Match (C := v.z.C) (v.source j)
      (v.z.origin x) (v.z.origin y)
      (v.z.tag x) (v.z.tag y)
      ((v.board.s.get j).val.outer⁻¹ x = y) := by
  have w := v.for_element (v.generator j) x y
  simp only [source,board,actual,List.get_eq_getElem,
    List.getElem_map,generator,Fin.val_cast] at w ⊢
  with_reducible_and_instances exact w

theorem read_move (j : Fin v.board.s.length) (k l : v.board.Site) :
    Match (C := v.z.C) (v.source j)
      (v.z.origin (v.position k)) (v.z.origin (v.position l))
      (v.z.tag (v.position k)) (v.z.tag (v.position l))
      (v.board.follows (v.board.s.get j) k l) := by
  unfold PointBoard.follows
  with_reducible_and_instances exact v.read_axes j (v.position k) (v.position l)

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
