module

public import Isomorphism.LogSquared.CoordinateRAM.PointScanWeight
public import Isomorphism.LogSquared.CoordinateRAM.PointHeavyFlag
public import Isomorphism.LogSquared.CoordinateRAM.PlainRows

@[expose] public section

/-! # Read the retained slot weight from the ordered recognition scan -/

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

variable (main : ∀ _ : α, GI.CFSG)
    (hp : Num Γ (fun i => (Scales.mk (d i)).P))
    (plain : ∀ i, ¬compress (C i) (a i))


variable [∀ i, Nontrivial (M i).V]

include h ha hp main plain in
theorem readOutcomeWeight :
    Num Γ (fun i => PositionTape.Branch.selectedWeight (C i) (a i)) := by
  obtain ⟨k,f,inj,w⟩ := plainRows h a ha main hp plain
  apply Num.congr (MatchPlay.weightOfScan w)
  intro i
  let d := plainDeck a k f inj i
  change MatchPlay.scanWeight d = _
  unfold PositionTape.Branch.selectedWeight
  split <;> rename_i ho <;> unfold MatchPlay.scanWeight
  · change Models.scan d.rows = none at ho
    rw [ho]
  · rename_i y
    change Models.scan d.rows = some y at ho
    rw [ho]

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
