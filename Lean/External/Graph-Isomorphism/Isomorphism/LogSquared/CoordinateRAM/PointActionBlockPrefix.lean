module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionStationary

@[expose] public section

/-! # Match the moving blocks with the exact prefix of the ambient position order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical


open GI.FiniteAlgebra GI.Vector.Affine PointBoard
open GI.FiniteAlgebra.ExtensionRows
open scoped TensorProduct
namespace JobTape
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open PointBoard.RosterRead
variable (y : ChiefJob) (i : Index y)

abbrev siteOf (x : Block y i) : (ambientBoard y i).X := Sum.inl x

abbrev slotOf (x : Block y i) : Slot y :=
  Native.place y.D y.covers y.main (atRow y i) x

abbrev markSites : List (ambientBoard y i).X :=
  (Native.original y.D y.covers y.main (atRow y i)).marks.map Sum.inr

theorem boardList : (ambientBoard y i).positions =
    (addresses y i).map (siteOf y i) ++ markSites y i :=
  RowPoints.position_order (Native.original y.D y.covers y.main (atRow y i))
    y.covers y.main (orbits y.D)

theorem boardIndex (j : Fin (addresses y i).length) :
    ((ambientBoard y i).numberAt (siteOf y i ((addresses y i).get j))).val = j.val := by
  have hj : j.val < (ambientBoard y i).positions.length := by
    rw [boardList,List.length_append,List.length_map]
    exact lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)
  have ht : (ambientBoard y i).positions.get ⟨j.val,hj⟩ = siteOf y i ((addresses y i).get j) := by
    change (ambientBoard y i).positions[j.val] = _
    have h : j.val < ((addresses y i).map (siteOf y i)).length := by rw [List.length_map]; exact j.isLt
    simp only [boardList,List.getElem_append_left h,List.getElem_map,List.get_eq_getElem]
  exact (congrArg (fun x => ((ambientBoard y i).numberAt x).val) ht.symm).trans
    ((ambientBoard y i).place_get ⟨j.val,hj⟩)

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
