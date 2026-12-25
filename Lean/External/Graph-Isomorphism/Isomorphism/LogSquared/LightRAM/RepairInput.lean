module

public import Isomorphism.LogSquared.LightRAM.RepairImage

@[expose] public section

/-! # Run restoration with no external linear-test input assumption -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Faithful GI.RAM.ShortRead GI.RAM.Quartic
open GI.FiniteAlgebra (Coordinates)
open GI.FiniteAlgebra.Transport Module
open GI.Position GI.Position.Batches GI.Position.Equalizer
open EqualizerRAM Elimination
open GI.RAM.Auxiliary.SingleExponential

namespace Repair

open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows MulOpposite

variable {α : Type} {Γ : Formula.Context α} {t : α → Patch} {aux : Solver}
open GI.LogSquared.Wide.Wire.CoordinatePlay
open PointBoard.Correction


set_option maxHeartbeats 900000 in
theorem supply : Requests aux := by
  intro α Γ t h r hr
  let D := fun i => (t i).question (r i)
  let c := fun i => (t i).x.B.e
  let : ∀ i, Module (ZMod (t i).x.B.p) (End (t i).x.B.F (t i).x.N.V) :=
    fun i => Module.compHom _ (algebraMap (ZMod (t i).x.B.p) (t i).x.B.F)
  let : ∀ i, IsScalarTower (ZMod (t i).x.B.p) (t i).x.B.F (End (t i).x.B.F (t i).x.N.V) :=
    fun _ => IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have n := h.visible.data.n
  have k := h.visible.field.size
  have p := h.visible.field.prime
  have dim : Num Γ (fun i => (D i).dimension) := n.mul n
  exact ⟨⟨p,h.width,expandedWidth c (fun i => (D i).basis) dim k,h.selected_tables r,
    expandedUnit c (fun i => (D i).basis) p dim k,h.matrices r⟩,h.sourceWord r,h.targetWord r hr⟩

theorem installed : Restores aux := restore supply

end Repair

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
