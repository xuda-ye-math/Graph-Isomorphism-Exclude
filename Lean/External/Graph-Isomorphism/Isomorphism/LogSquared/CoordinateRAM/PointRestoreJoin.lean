module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreSelected

@[expose] public section

/-! # Bound the transversal by the chart rate and keep the trial order -/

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

abbrev bound := 2^(GI.LogSquared.Positions.Mixed.Chart.rate *
  (LinearLayout.mass a.A a.w + a.u))

abbrev joined := kernelRows a (r := r) z ++ (selected a h main z).generators

theorem index : (listGroup (joined a h main z)).index ≤ bound a := by
  rw [joined,listGroup_append,kernelRows,joinList_eq]
  exact (selected a h main z).index

omit [Fintype a.I] in
theorem faithful : Function.Injective (act a.stabilizerAction z) :=
  (a.upper_injective.comp a.fixedGroup.subtype_injective).comp (branch z).subtype_injective

omit [Fintype a.I] in
theorem ordered :
    (internal z.generators).map (act a.stabilizerAction z) =
      z.generators.map a.stabilizerAction := by
  have e := congrArg (List.map (⇑a.stabilizerAction)) (internal_map z.generators)
  rw [List.map_map] at e
  exact e

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
