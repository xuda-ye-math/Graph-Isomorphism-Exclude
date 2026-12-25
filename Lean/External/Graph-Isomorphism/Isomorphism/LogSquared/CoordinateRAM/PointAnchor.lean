module

public import Isomorphism.LogSquared.CoordinateRAM.PointWidthRule

@[expose] public section

/-! # The length at the orbit anchor in the order of the scan -/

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

theorem scan_length (z : Input) [Fintype (Whole z.C z.c z.main z.O)]
    (s : List z.R.group) (hs : listGroup s = z.R.limit z.c z.main z.O)
    (ft : Fintype (z.R.Blocks z.c z.main z.O)) (de : DecidableEq (z.R.Blocks z.c z.main z.O))
    (x : z.R.Blocks z.c z.main z.O) :
    (scan z s hs).localLength
      (@SlotOrbit.first _ _ _ (z.R.blockPerm z.c z.main z.O) ft de (z.R.inside z.c z.main z.O s hs)
        (z.R.blockList z.c z.main z.O) x) = (scan z s hs).width x := by
  revert ft de
  let F : Fintype (z.R.Blocks z.c z.main z.O) := inferInstance
  let E : DecidableEq (z.R.Blocks z.c z.main z.O) := inferInstance
  intro ft de
  have ef : ft = F := Subsingleton.elim _ _
  have ed : de = E := Subsingleton.elim _ _
  subst ft de
  exact ((scan z s hs).width_rule x).symm

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
