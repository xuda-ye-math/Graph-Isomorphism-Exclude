module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionKept
public import Isomorphism.LogSquared.CoordinateRAM.PointActionCellUnits

@[expose] public section

/-! # Realize the scalar matrix unit at every line slot -/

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

abbrev unitFamily (x : C.activeSlots ⊕ C.otherSlots) :=
  Units.matrix (basis C c main (label C c main r) x) (j x) (k x)

theorem line_unit (x : C.activeSlots ⊕ C.otherSlots) (h : lineIndex C c main x) :
    unitFamily C c main r j k x = 1 :=
  TensorEntry.singleton_unit _ (line_width C c main _ x h) _ _

theorem spectral_unit (b : C.otherSlots) :
    Compatible C c main r A (unitFamily C c main r j k) (.inr b) := by
  intro v
  rw [line_unit C c main r j k (.inr b) trivial]
  exact (spectral_preserves C c main r b).1 v

theorem active_line (i : C.activeSlots) (h : (Native.refined C c main).rows i ≠ none)
    (ha : A i = 1) : Compatible C c main r A (unitFamily C c main r j k) (.inl i) := by
  intro v
  rw [line_unit C c main r j k (.inl i) h, factors, ha]
  rfl

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
