module

public import Isomorphism.LogSquared.CoordinateRAM.QuadraticResult

@[expose] public section

/-! # Read all four families from the chief survey -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native
open GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical
open GI.RAM.First.Quartic.Inflation.Affine
open ModelPlay

open Module


theorem quadraticFamily : FamilyRead true true := by
  intro α Γ y h a ha f fst snd
  have plain := fun i => ((refine_iff (y i).D (a i)).mp (f i)).1
  refine quadraticResult (layers h) a ha (fun i => (y i).main) h.scale plain
    (trialSpace h a ha f) (readTrial h a ha f).2 ?_ ?_
  · intro i
    exact lt_of_lt_of_le (by decide : 0 < 20) (chosenAnswer (y i).D (a i) (f i)).1.fits.1
  intro i
  exact quadraticSource (y i) (a i) (f i) (fst i) (snd i)

theorem recover_fixed (fixed : FixedVisible) : Renders :=
  recover_orthogonal quadraticFamily fixed

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
