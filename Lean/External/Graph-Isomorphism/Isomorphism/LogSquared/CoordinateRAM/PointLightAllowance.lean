module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightReserve
public import Isomorphism.LogSquared.CoordinateRAM.PointPairSupply

@[expose] public section

/-! # Supply the light reserve from the chief job parameters -/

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
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))



include h in
theorem supplyLightBudget {x : α → PointBoard} (e : ∀ i, (branch (y i) (r i)).board = x i) :
    StackRead.LightBudget Γ x := by
  obtain rfl : x = (fun i => (branch (y i) (r i)).board) := (funext e).symm
  have u := Num.const Γ 64
  have v := (Num.const Γ 129).mul (Cap.log_num ((weight_num h).add (Num.const Γ 2)))
  have k : Num Γ (fun i => Cutoff.slots (y i).N.action.weight) :=
    (u.iteLe v v u).congr fun _ => (max_def ..).symm
  exact ⟨k,⟨_,upperRead h,fun i => nameUpper (y i) (r i)⟩,
    ⟨_,Cap.fixed_power ((weight_num h).add (Num.const Γ 2)) 258,
      fun i => Native.slots_power (y i).N.action.weight⟩⟩

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
