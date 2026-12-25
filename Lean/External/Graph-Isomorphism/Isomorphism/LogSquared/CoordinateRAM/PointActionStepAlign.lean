module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepAssemble

@[expose] public section

/-! # Reindex a lifted operator before taking its quotient entry -/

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


def alignEnd (v : ChiefJob) (x a : v.D.activeSlots) (e : x = a) (A : Physical.ActiveEnd v.D a) :
    Physical.ActiveEnd v.D x := e.symm ▸ A

theorem alignTable {y : α → ChiefJob}
    (x a : ∀ b, (y b).D.activeSlots) (e : ∀ b, x b = a b)
    (A : ∀ b, Physical.ActiveEnd (y b).D (a b)) (ht : ActiveTable Γ (y := y) a A) :
    ActiveTable Γ (y := y) x (fun b => alignEnd (y b) (x b) (a b) (e b) (A b)) := by
  have h : x = a := funext e
  subst a
  exact ht

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
