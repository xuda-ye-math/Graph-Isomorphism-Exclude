module

public import Isomorphism.LogSquared.CoordinateRAM.SymplecticResult
public import Isomorphism.LogSquared.CoordinateRAM.UnitaryResult

@[expose] public section

/-! # Dispatch the two matrix covers from the first two observed bits -/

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

private theorem symplecticTag {n : ℕ} (x : Answer n)
    (ha : TensorPlay.firstBit (markOf x) = false)
    (hb : TensorPlay.nextBit (markOf x) = true) : x.2 = .sp := by
  obtain ⟨j,t⟩ := x
  cases t <;> first | rfl | contradiction

private theorem unitaryTag {n : ℕ} (x : Answer n)
    (ha : TensorPlay.firstBit (markOf x) = true)
    (hb : TensorPlay.nextBit (markOf x) = false) : x.2 = .su := by
  obtain ⟨j,t⟩ := x
  cases t <;> first | rfl | contradiction

theorem symplecticFamily : FamilyRead false true := by
  intro α Γ y h a ha f hd hl
  exact symplecticResult h a ha f fun i =>
    symplecticTag (chosenAnswer (y i).D (a i) (f i)) (hd i) (hl i)

theorem unitaryFamily : FamilyRead true false := by
  intro α Γ y h a ha f hd hl
  exact unitaryResult h a ha f fun i =>
    unitaryTag (chosenAnswer (y i).D (a i) (f i)) (hd i) (hl i)

theorem recover_orthogonal (quadratic : FamilyRead true true) (fixed : FixedVisible) :
    Renders := recover_polar symplecticFamily unitaryFamily quadratic fixed

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
