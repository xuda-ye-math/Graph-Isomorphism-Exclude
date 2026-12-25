module

public import Isomorphism.LogSquared.CoordinateRAM.Recognize
public import Isomorphism.SingleExponential.Chief.Factor
public import GIReduce.LogSquared.Coordinates.NativeLetters

@[expose] public section

/-! # Recognize the alternating quotient even below the former size cutoff -/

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

include h ha in
theorem compression : Num Γ (fun i => bit (compress (C i) (a i))) := by
  let V := fun i => Descent.View.numberedSubgroup ((C i).upperSection (a i))
  apply largeTest V (fun i => (C i).upperGenerators (a i)) (fun i => (C i).upperGenerators_top (a i))
    (T := fun i => (C i).movingType (a i)) (fun i => (C i).upperRead (a i))
    (fun i => (C i).upperRead_onto (a i)) (fun i => (C i).factorLow (a i))
    (fun i => (C i).factorLow_eq (a i))
  · exact h.data.degree.congr fun i => (h.view i).size.symm
  · apply Word.congr (h.upperWords a ha)
    intro i
    exact (h.view i).numberedSubgroup_list _ ((C i).upperGenerators (a i))
  apply Word.congr (h.factorWords a ha)
  intro i
  exact (h.view i).numberedSubgroup_list _ ((C i).factorLow (a i))

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
