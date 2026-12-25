module

public import Isomorphism.LogSquared.CoordinateRAM.Alternating
public import GIReduce.LogSquared.Coordinates.RowDigits

@[expose] public section

/-! # Read the canonical letter frame from any compressed factor -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open GI.RAM.First.Affine.Chart GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
open GI.RAM.First.Quartic.Inflation.Affine
open scoped _root_.Classical

variable {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, GI.Vector.Affine.Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)
    (a : ∀ i, (C i).activeSlots) (ha : Spectral.At Γ (fun i => (C i).activeRows) a)
variable (nd : Num Γ d) (hl : ∀ i, compress (C i) (a i))

abbrev sampleFrame (i : α) : Letters.Frame where
  s := Fintype.card (P i)
  d := d i
  A := (C i).upperSection (a i)
  T := (C i).movingType (a i)
  eqT := (C i).factorEq (a i)
  p := (presentation (C i) (a i) (hl i)).rebase
    ((C i).factorLow (a i)) ((C i).factorLow_eq (a i)) ((C i).factorLow_length (a i))
  hit := (presentation (C i) (a i) (hl i)).rebaseHit
    ((C i).factorLow (a i)) ((C i).factorLow_eq (a i)) ((C i).factorLow_length (a i))

include h ha nd
theorem sampleReady : Letters.Ready Γ (sampleFrame a hl) := by
  apply Letters.ready Locate.candidatesComputer _ (fun _ => rfl)
    (fun i => (presentation (C i) (a i) (hl i)).rebaseHit_eq
      ((C i).factorLow (a i)) ((C i).factorLow_eq (a i)) ((C i).factorLow_length (a i)))
    (h.data.degree.congr fun i => (h.view i).size.symm) nd
  · apply Word.congr (h.upperWords a ha)
    intro i
    exact (h.view i).numberedSubgroup_list _ ((C i).upperGenerators (a i))
  apply Word.congr (h.factorWords a ha)
  intro i
  exact (h.view i).numberedSubgroup_list _ ((C i).factorLow (a i))

theorem letterCount :
    Num Γ (fun i => Physical.count (C i) (a i) (hl i)) :=
  (sampleReady h a ha nd hl).count

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
