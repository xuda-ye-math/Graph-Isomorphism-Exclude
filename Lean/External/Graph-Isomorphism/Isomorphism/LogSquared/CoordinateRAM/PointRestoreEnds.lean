module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreEntries

@[expose] public section

/-! # Identify the source and the two successive pullbacks of the target -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq

variable (a : PointBoard) [Fintype a.I] {r : ℕ}
    (h : LinearLayout a.A a.w a.u r a.p) (main : CFSG)
    (z : GeneratorCoset a.fixedGroup)

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (M : LineModel a.A F V) {n : ℕ}
    (b : Basis (Fin n) F V) (v w : V) (t : a.upper)


abbrev rankOne (k : Fin n) := (b.coord k).smulRight v

theorem singletonRows : cyclicRows (Basis.singleton (Fin 1) F) v = [v] := by
  simp only [cyclicRows,GI.FiniteAlgebra.Coordinates.fromBasis,
    show List.finRange 1 = [0] from rfl,List.map_cons,List.map_nil,Basis.singleton_apply,
    cyclicMap_apply,MulOpposite.op_one,one_smul]

abbrev destination (g : branch z) :=
  let R := a.D.context M
  (R.action.comap (sectionMap a)).act (g.val * z.rep)⁻¹ ((R.move t.val 1).symm w)

theorem requestSource (g : branch z) :
    (request a h main z M b v w t g).source = (List.finRange n).map (rankOne b v) := by
  change ProjectiveRight.endRows b (cyclicRows (Basis.singleton (Fin 1) F) v) = _
  rw [singletonRows,ProjectiveRight.endRows,List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem requestTarget (g : branch z) :
    (request a h main z M b v w t g).target =
      (List.finRange n).map (rankOne b (destination a z M w t g)) := by
  let R := a.D.context M
  change ProjectiveRight.shiftedRows (R.action.comap (sectionMap a)) b
    (cyclicRows (Basis.singleton (Fin 1) F) ((R.move t.val 1).symm w)) (g.val*z.rep) = _
  rw [singletonRows,ProjectiveRight.shiftedRows,List.map_cons,List.map_nil,
    ProjectiveRight.endRows,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
