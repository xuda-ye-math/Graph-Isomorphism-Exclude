module

public import Isomorphism.LogSquared.CoordinateRAM.PointRatio

@[expose] public section

/-! # Lift a numbered inner automorphism at a retained slot -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.LogSquared.Models GI.LogSquared.Coordinates.Native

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

open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Coordinates


open RowPoints
variable (c : ∀ _ : α, CoverFacts)


include h ha main hp plain in
theorem plainPreimage (j : ∀ i, Fin (factorRows (c i) (main i) (a i)).length)
    (hj : Num Γ (fun i => (j i).val)) :
    ∃ g : ∀ i, (C i).slotFix (a i), Scan.Table Γ (fun i => u i (g i).val) ∧
      ∀ i, ((C i).movingAut (a i)).rangeRestrict (g i) =
        innerAction ((C i).movingAut_full (a i)) ((factorRows (c i) (main i) (a i)).get (j i)) := by
  obtain ⟨hc,k,f,hk,inj,hf⟩ := smallView h a ha main hp plain
  let _ : ∀ i, DecidableEq ((C i).movingType (a i)) := fun i => (C i).factorEq (a i)
  have w : MatchPlay.Ready Γ (plainDeck a k f inj) :=
    ⟨hk,QuarticProjection.enumerate f inj hk hc
      (fun i => ((C i).moving_card (a i)).le) (fun i => generators (C i) (a i)) hf⟩
  have v := actualRows a main c k f inj w
  exact upperRepresentative h a ha f inj hk hf _ (v.get w j hj)

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
