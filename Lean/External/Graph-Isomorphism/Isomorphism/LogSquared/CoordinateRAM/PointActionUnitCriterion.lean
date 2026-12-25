module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionOldUnit

@[expose] public section

/-! # Reduce the whole unit family to one condition per active block -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Affine GI.LogSquared.Models
open GI.Vector.Source GI.Position.Batches
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace Tape
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (C : N.Chief)
    [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)
    (r : Physical.Row C c main)
open Module GI.Vector.Coordinates GI.Vector.Affine.Frame Native.Physical

open Decompose

variable (j k : ∀ x, Fin (width C c main (label C c main r) x))
    (A : ∀ i, ActiveEnd C i)

def Implements (i : C.activeSlots) (T : ActiveEnd C i) : Prop :=
  ((Native.refined C c main).rows i ≠ none → T = 1) ∧
    ∀ he : (Native.refined C c main).rows i = none, ∀ v,
      oldProjection C c main r i (T v) =
        oldUnit C c main r j k i he (oldProjection C c main r i v)

theorem unit_compatible (h : ∀ i, Implements C c main r j k i (A i))
    (x : C.activeSlots ⊕ C.otherSlots) :
    Compatible C c main r A (unitFamily C c main r j k) x := by
  cases x with
  | inr b => exact spectral_unit C c main r j k A b
  | inl i =>
    by_cases he : (Native.refined C c main).rows i = none
    · exact surviving_unit C c main r j k A i he ((h i).2 he)
    exact active_line C c main r j k A i he ((h i).1 he)

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
