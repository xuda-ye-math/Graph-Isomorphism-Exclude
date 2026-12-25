module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionScaleAssembly

@[expose] public section

/-! # Reduce tensor evaluation to normalized moving and original retained reads -/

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

theorem scaleFromCells (a : Scale) (p : MovingRead a) (q : CellRead Retained) : ScaledLocal a := by
  intro α Γ y h i hi cut g hg hn z β Δ e inc x hx r hr s hs
  let v := fun b => gridSlot (y (e b)) (i (e b)) (g (e b)) (x b)
  have hv : SlotKnown Δ (fun b => y (e b)) v :=
    Num.congr hx fun b => slot_index (y (e b)) (i (e b)) (g (e b)) (x b)
  exact scaledCells a p q _ (h.pull e inc) (fun b => i (e b)) (hi.weaken inc) (cut.weaken inc)
    (fun b => g (e b)) (hg.pull inc) (fun b => hn (e b)) x hv r hr s hs


theorem renderByScale (a : Scale) (p : MovingRead a) (r : CellRead Retained)
    (q : SolverInputs) : JobTape.ReadsObserved :=
  renderScaledLocal a (scaleFromCells a p r) q

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
