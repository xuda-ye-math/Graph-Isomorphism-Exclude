module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepMatch

@[expose] public section

/-! # Match row and column ordinals in the quotient basis -/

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

theorem matchOrdinals (v : ChiefJob) (i : Index v) (z : Block v i) (m : Fin (cellCount v i z))
    (r s : Fin (cellWidth v i z)) :
    ∃ j k : Fin (Tape.activeWidth v.D v.covers v.main (atRow v i) (baseSlot v i z)),
      j.val = r.val ∧ k.val = s.val ∧
        let c := Tape.activeBasis v.D v.covers v.main (atRow v i) (baseSlot v i z)
        c.repr (actionAt v i z m (c k)) j = cellAt v i z m r s := by
  with_reducible_and_instances
    exact ⟨r,s,rfl,rfl,action_matches v i z m r s⟩

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
