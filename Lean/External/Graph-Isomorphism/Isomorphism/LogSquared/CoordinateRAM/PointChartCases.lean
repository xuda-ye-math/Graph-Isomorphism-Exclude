module

public import Isomorphism.LogSquared.CoordinateRAM.PointWholeOrder
public import Isomorphism.LogSquared.CoordinateRAM.PointChartRetained

@[expose] public section

/-! # Identify the two group structures on a whole block -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models

namespace RowPoints
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief} [Nontrivial N.V] [DecidableEq P]
    (R : Row C) (c : CoverFacts) (main : GI.CFSG) (O : SlotOrbit C.activePerm)

open scoped _root_.Classical

theorem actions_whole (a : Whole C c main O) :
    chartActions (localChart R c main O (.inr a)) =
      chartActions (Row.wholePick c main O a).chart :=
  transport_actions rfl (group_whole R c main O a) rfl (chart_whole R c main O a)

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
