module

public import Isomorphism.LogSquared.CoordinateRAM.PointBoard
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Images

@[expose] public section

/-! # Address a point by its position and its local row before projection -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}

variable (a : PointBoard)

abbrev Site := Fin a.positions.length
abbrev span (i : a.Site) := (a.locals (a.positions.get i)).length
abbrev Cell := Σ i : a.Site, Fin (a.span i)
def band (i : a.Site) : List a.Cell :=
  (List.finRange (a.span i)).map (fun j => ⟨i,j⟩)
def cells := (List.finRange a.positions.length).flatMap a.band

def point (c : a.Cell) : a.A.Point :=
  a.A.pointsEquiv.symm ⟨a.positions.get c.1,(a.locals (a.positions.get c.1)).get c.2⟩

theorem interval (i : a.Site) :
    (a.band i).map a.point = (a.locals (a.positions.get i)).map
      (fun g => a.A.pointsEquiv.symm ⟨a.positions.get i,g⟩) := by
  rw [band,List.map_map]
  exact (List.map_map (l := List.finRange (a.span i))
    (f := (a.locals (a.positions.get i)).get)
    (g := fun g => a.A.pointsEquiv.symm ⟨a.positions.get i,g⟩)).symm.trans
      (by rw [List.map_get_finRange])

theorem cells_eq : a.cells.map a.point = a.points := by
  rw [cells,List.map_flatMap]
  simp only [interval]
  exact (List.flatMap_map (l := List.finRange a.positions.length) (f := a.positions.get)
    (g := fun i => (a.locals i).map fun g => a.A.pointsEquiv.symm ⟨i,g⟩)).symm.trans
      (by rw [List.map_get_finRange]; rfl)

def atIndex (j : Fin a.points.length) : a.Cell :=
  a.cells.get (Fin.cast ((List.length_map _).symm.trans
    (congrArg List.length a.cells_eq)).symm j)

theorem point_get (j : Fin a.points.length) :
    a.point (a.atIndex j) = a.points.get j := by
  have e : ∀ (l : List a.A.Point) (h : a.cells.map a.point = l) (k : Fin l.length),
      a.point (a.cells.get (Fin.cast ((List.length_map _).symm.trans
        (congrArg List.length h)).symm k)) = l.get k := by
    rintro _ rfl k
    simp only [List.get_eq_getElem,List.getElem_map,Fin.val_cast]
  exact e _ a.cells_eq j

def address (c : a.Cell) := Codec.nat.put c.1.val ++ (Codec.nat.put c.2.val ++ [])

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
