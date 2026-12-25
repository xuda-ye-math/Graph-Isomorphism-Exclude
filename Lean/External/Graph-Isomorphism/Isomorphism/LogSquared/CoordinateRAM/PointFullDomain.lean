module

public import Isomorphism.LogSquared.CoordinateRAM.PointAddress
public import GIReduce.LogSquared.Positions.ChartDomain

@[expose] public section

/-! # The undeduplicated cells enumerate the entire lifted action exactly once -/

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

variable (a : PointBoard)

abbrev coverAt (z : a.X) := a.D.atColor (a.A.color z)
abbrev coverDomain := a.D.lifted.points a.positions a.coverAt

open GI.LogSquared.Positions.Mixed.Chart

abbrev upper := a.D.subgroup a.s
abbrev sources := asMembers a.upper (a.D.raised a.s) rfl

theorem sources_top : listGroup a.sources = ⊤ := asMembers_generated _ _ _

theorem coverFull (p : a.D.lifted.Point) : p ∈ a.coverDomain := ordered_full a.D p

theorem coverDistinct : a.coverDomain.Nodup := ordered_distinct a.D

theorem domain_order :
    (domain a.D a.upper.subtype a.upper.subtype_injective).points = a.coverDomain := rfl

theorem coverLength (i : a.Site) :
    a.span i = (a.coverAt (a.positions.get i)).length := by
  simp only [span,locals,ChartNumber.localRows,coverAt,Atlas.atColor,List.length_map]

def fullPoint (c : a.Cell) : a.D.lifted.Point :=
  a.D.lifted.pointsEquiv.symm ⟨a.positions.get c.1,
    (a.coverAt (a.positions.get c.1)).get (c.2.cast (a.coverLength c.1))⟩

theorem fullBand (i : a.Site) :
    (a.band i).map a.fullPoint = (a.coverAt (a.positions.get i)).map
      (fun g => a.D.lifted.pointsEquiv.symm ⟨a.positions.get i,g⟩) := by
  rw [band,List.map_map]
  let v := a.coverAt (a.positions.get i)
  let f := fun g : a.D.lifted.locals (a.A.color (a.positions.get i)) => a.D.lifted.pointsEquiv.symm ⟨a.positions.get i,g⟩
  have e (n : ℕ) (h : n = v.length) :
      (List.finRange n).map (fun j => f (v.get (j.cast h))) = v.map f := by
    subst n
    exact (List.map_map (l := List.finRange v.length) (f := v.get) (g := f)).symm.trans
      (by rw [List.map_get_finRange])
  exact e _ (a.coverLength i)

theorem fullCells : a.cells.map a.fullPoint = a.coverDomain := by
  rw [cells,List.map_flatMap]
  simp only [fullBand]
  exact (List.flatMap_map (l := List.finRange a.positions.length) (f := a.positions.get)
    (g := fun i => (a.coverAt i).map fun g => a.D.lifted.pointsEquiv.symm ⟨i,g⟩)).symm.trans
      (by rw [List.map_get_finRange]; rfl)

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
