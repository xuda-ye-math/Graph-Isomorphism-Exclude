module

public import Isomorphism.LogSquared.CoordinateRAM.RowScan
public import Isomorphism.LogSquared.CoordinateRAM.NameMerge

@[expose] public section

/-! # Merge all row replies in order, preserving unsuccessful records -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Position.Batches GI.Vector.Source
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule

open GI.FiniteAlgebra.Dispatch

section
variable (y : ChiefJob) (i : Index y)

theorem rowFaithful : Function.Injective (rowAct y i) :=
  y.view.faithful.comp Subtype.val_injective

theorem rowMergeRaw (zs : List (Option (GI.GeneratorCoset (stabilizerAt y i)))) :
    Listed.Merge.raw y.s (Codec.nat.put zs.length ++ zs.flatMap (Solvable.reply (rowAct y i))) =
      Solvable.reply (rowAct y i) (GI.GeneratorCoset.merge zs) := by
  let R : Numbered y.s y.s (stabilizerAt y i) :=
    { action := rowAct y i
      injective := rowFaithful y i
      gens := initialRows y i
      generated := first_top y.D y.covers y.main (atRow y i)
      classBound := GI.GammaHat.of_injective _ (rowFaithful y i) (GI.GammaHat.perm (by simp)) }
  have eq := Listed.Merge.raw_eq R zs
  rw [Listed.Merge.stream_eq] at eq
  exact eq

end

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
