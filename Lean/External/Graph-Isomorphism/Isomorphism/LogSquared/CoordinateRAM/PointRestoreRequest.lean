module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreSelected

@[expose] public section

/-! # Identify the exact ordered answers used by the restoration plan -/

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
    (service : LinearReplies a.D (sectionMap a) (named a.D a.upper.subtype)
      (F := F) (V := V) (section_injective a) h main)

abbrev request (g : branch z) :=
  let L := points a z
  let R := a.D.context M
  (selected a h main z).question L.ρ L.points L.faithful L.covers
    (R.action.comap (sectionMap a)) b (cyclicRows (Basis.singleton (Fin 1) F) v)
    (cyclicRows (Basis.singleton (Fin 1) F) ((R.move t.val 1).symm w))
    (branch z).subtype z.rep g

abbrev result (g : branch z) :=
  (service z (request a h main z M b v w t g)).answer

theorem exact_result
    (c : a.upper → Tables.Subset.Cells a.fixedGroup (Short a.A a.w a.u r)) :
    (a.plan M h main b v w c service).correction t z =
      finish (branch z).subtype z.rep
        (retain (points a z).ρ (points a z).points
          (restore (kernelRows a (r := r) z) (selected a h main z).T (tails a h main z)
            (result a h main z M b v w t service))) := by
  unfold PointBoard.plan
  dsimp only [recover]
  rw [Selection.plan_run]

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
