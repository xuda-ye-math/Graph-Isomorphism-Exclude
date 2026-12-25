module

public import Isomorphism.LogSquared.CoordinateRAM.SmallView
public import Isomorphism.LogSquared.MatchRAM.Scan
public import Isomorphism.First.Quartic.Projection.Enumerate

@[expose] public section

/-! # Enumerate the exact ordered recognition table only after the size check -/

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

def plainDeck (k : α → ℕ) (f : ∀ i, (C i).movingType (a i) →* Perm (k i))
    (inj : ∀ i, Function.Injective (f i)) (i : α) : MatchPlay.Deck :=
  ⟨_,inferInstance,(C i).factorEq (a i),k i,f i,inj i,
    (table (C i) (a i)).rows,(table (C i) (a i)).all⟩

include h ha hp main plain
theorem plainRows :
    ∃ k : α → ℕ, ∃ f : ∀ i, (C i).movingType (a i) →* Perm (k i),
    ∃ inj : ∀ i, Function.Injective (f i), MatchPlay.Ready Γ (plainDeck a k f inj) := by
  obtain ⟨hc,k,f,hk,inj,hg⟩ := smallView h a ha main hp plain
  let _ : ∀ i, DecidableEq ((C i).movingType (a i)) := fun i => (C i).factorEq (a i)
  exact ⟨k,f,inj,hk,QuarticProjection.enumerate f inj hk hc
    (fun i => ((C i).moving_card (a i)).le) (fun i => generators (C i) (a i)) hg⟩

theorem encodedOutcome :
    Word Γ (fun i => MatchPlay.resultCode (outcome (C i) (a i))) := by
  obtain ⟨k,f,inj,w⟩ := plainRows h a ha main hp plain
  have e := MatchPlay.scan w
  dsimp only [plainDeck] at e
  unfold outcome
  exact e

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
