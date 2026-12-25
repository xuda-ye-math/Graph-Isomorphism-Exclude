module

public import Isomorphism.LogSquared.CoordinateRAM.PointScanRows

@[expose] public section

/-! # Compare a loop with the quotient of two specified projected rows -/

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


variable [∀ i, Nontrivial (M i).V]
variable (g : ∀ i, (C i).slotFix (a i))
    (hg : Scan.Table Γ (fun i => u i (g i).val))


open RowPoints
variable (c : ∀ _ : α, CoverFacts)

omit [∀ i, Nontrivial (M i).V] [∀ i, DecidableEq (P i)] in
theorem actualRows (k : α → ℕ) (f : ∀ i, (C i).movingType (a i) →* Perm (k i))
    (inj : ∀ i, Function.Injective (f i))
    (w : MatchPlay.Ready Γ (plainDeck a k f inj)) :
    MatchPlay.Items Γ (plainDeck a k f inj) (fun i => factorRows (c i) (main i) (a i)) := by
  apply Word.congr (MatchPlay.scanRows w)
  intro i
  let d := plainDeck a k f inj i
  change d.block (MatchPlay.resultRows d) = d.block (factorRows (c i) (main i) (a i))
  apply congrArg d.block
  unfold factorRows
  split <;> rename_i ho <;> unfold MatchPlay.resultRows
  · change Models.scan d.rows = none at ho
    rw [ho]
    rfl
  · rename_i y
    change Models.scan d.rows = some y at ho
    rw [ho]
    exact MatchPlay.trialList_eq d y (outcome_some (C i) (a i) (c i) (main i) ho)

include h ha hg main hp plain in
theorem compareRatio (j l : ∀ i, Fin (factorRows (c i) (main i) (a i)).length)
    (hj : Num Γ (fun i => (j i).val)) (hl : Num Γ (fun i => (l i).val)) :
    Num Γ (fun i => bit (innerAction ((C i).movingAut_full (a i))
      (((factorRows (c i) (main i) (a i)).get (j i))⁻¹ *
        (factorRows (c i) (main i) (a i)).get (l i)) =
      ((C i).movingAut (a i)).rangeRestrict (g i))) := by
  obtain ⟨hc,k,f,hk,inj,hf⟩ := smallView h a ha main hp plain
  let _ : ∀ i, DecidableEq ((C i).movingType (a i)) := fun i => (C i).factorEq (a i)
  have w : MatchPlay.Ready Γ (plainDeck a k f inj) :=
    ⟨hk,QuarticProjection.enumerate f inj hk hc
      (fun i => ((C i).moving_card (a i)).le) (fun i => generators (C i) (a i)) hf⟩
  have v := actualRows a main c k f inj w
  exact innerTest h a ha g hg f inj hk hf _ (MatchPlay.quotientAt w v j l hj hl)

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
