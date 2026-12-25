module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepEntry

@[expose] public section

/-! # Install the local reader under every change of context -/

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

theorem includeLocal (p : LocalCells) : StepInputs := by
  intro α Γ y h i hi cut g hg _ x hx q β Δ e inc r hr s hs
  have c : PermList Δ (fun b => cutRows (y (e b)) (i (e b))) := Word.weaken cut inc
  have t : SlotKnown Δ (fun b => y (e b))
      (fun b => gridSlot (y (e b)) (i (e b)) (g (e b)) (x (e b))) := Num.weaken hx inc
  with_reducible_and_instances
    exact measuredStep (h.pull e inc) (fun b => i (e b)) (hi.weaken inc) c
      (fun b => g (e b)) (fun b => x (e b)) t
      (fun b => q (e b)) (hg.pull inc) p r hr s hs

theorem fromLocal (p : LocalCells) (q : SolverInputs) : JobTape.ReadsObserved :=
  fromSteps (includeLocal p) q

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
