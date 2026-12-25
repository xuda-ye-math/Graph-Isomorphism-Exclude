module

public import Isomorphism.LogSquared.CoordinateRAM.PointRetainedLaw
public import Isomorphism.LogSquared.CoordinateRAM.PointScanLaw

@[expose] public section
/-! # Read the retained chart multiplication law from the ordered recognition scan -/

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


include h ha hp main plain in
theorem readOutcomeLaw (c : ∀ _ : α, CoverFacts)
    {j k m : α → ℕ} (hj : Num Γ j) (hk : Num Γ k) (hm : Num Γ m) :
    Num Γ (fun i => bit (RowPoints.outcomeLaw (c i) (main i) (a i) (j i) (k i) (m i))) := by
  obtain ⟨z,f,inj,w⟩ := plainRows h a ha main hp plain
  apply Num.congr (MatchPlay.lawOfScan w hj hk hm)
  intro i
  apply congrArg (fun g : PointBoard.Law => bit (g (j i) (k i) (m i)))
  let d := plainDeck a z f inj i
  change MatchPlay.scanLaw d = _
  unfold RowPoints.outcomeLaw
  split <;> rename_i ho <;> unfold MatchPlay.scanLaw
  · change Models.scan d.rows = none at ho
    rw [ho]
  · rename_i y
    change Models.scan d.rows = some y at ho
    rw [ho]
    exact (MatchPlay.coverLaw d y (outcome_some (C i) (a i) (c i) (main i) ho)).symm

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
