module

public import Isomorphism.LogSquared.CoordinateRAM.PointBranchScan

@[expose] public section

/-! # The length at the actual restricted representative determines the block span -/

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


theorem fromAnchor (b : α → Branch) (a : ∀ i, (b i).Block)
    (m : Num Γ (fun i => (b i).localLength ((b i).representative (a i)))) :
    Num Γ (fun i => (b i).width (a i)) :=
  Num.congr m (fun i => ((b i).width_rule (a i)).symm)

theorem widths (len : ReadsLocalLengths) : ReadsWidths := by
  intro α Γ y h l r hr u a ha
  unfold ReadsLocalLengths at len
  have t := (navigation h r hr a ha u).1
  with_reducible_and_instances
    exact fromAnchor (fun i => branch (y i) (r i)) a (len y h l r hr u _ t)

theorem recoverOrders (lit : ReadsLightOrders) (p : ReadsProducts) (a : ReadsObserved) :
    Renders := recover (widths (localLengths lit)) p a

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
