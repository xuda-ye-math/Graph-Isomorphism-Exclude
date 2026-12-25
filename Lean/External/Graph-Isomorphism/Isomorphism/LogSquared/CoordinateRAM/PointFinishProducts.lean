module

public import Isomorphism.LogSquared.CoordinateRAM.PointWholeTest

@[expose] public section

/-! # Read all local products from the actual row and its ordered cut generators -/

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

namespace JobTape
open GI.RAM.First.Quartic.OrbitScan GI.Vector.Coordinates PositionTape
open RowPoints

theorem plainTests : ReadsPlainProducts := by
  intro α Γ y h _ r _ _ z hz t ht k l hk hl
  let a := fun i => (z i).val
  have ha : Spectral.At Γ (fun i => (y i).D.activeRows) a := by
    obtain ⟨j,hj,he⟩ := hz
    refine ⟨j,hj,fun i => (he i).trans ?_⟩
    rfl
  with_reducible_and_instances exact retained h r z ha t ht k l hk hl

theorem allProducts : ReadsProducts := products (stationary plainTests)

theorem boardTests : ReadsTests := tests spans allProducts

theorem recoverObserved (o : ReadsObserved) : Renders := recoverTables allProducts o

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
