module

public import Isomorphism.Enumeration.Chief.Letters
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Active.Projector

@[expose] public section

/-!
# Reading a retained subset

A selected label need only give the membership bit of a specified
letter. This test is required on the branch using natural letters.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open GI.RAM.First.Affine.Chart
open scoped Classical

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)
    [∀ i, Nontrivial (M i).V]

variable (a : ∀ i, (C i).activeSlots) (ha : Spectral.At Γ (fun i => (C i).activeRows) a)

open GI.Enumeration GI.FiniteAlgebra Module

variable (hd : ∀ i, 5 ≤ d i) (nd : Num Γ d) (hw : Num Γ (fun i => workScale (d i)))
    (main : ∀ _ : α, GI.CFSG.Factors) (hl : ∀ i, (C i).needsLetters (a i))


def VisibleSubset {α : Type} (Γ : Context α) {n : α → ℕ} (B : ∀ i, Finset (Fin (n i))) : Prop :=
  ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ v : ∀ z, Fin (n (e z)), Num Δ (fun z => (v z).val) →
      Num Δ (fun z => bit (v z ∈ B (e z)))

def VisibleLabel (Γ : Context α) (C : ∀ i, (M i).Chief)
    (main : ∀ _ : α, GI.CFSG.Factors) (a : ∀ i, (C i).activeSlots)
    (l : ∀ i, ((C i).simpleSlots (main i)).pieces (a i) |>.I) : Prop :=
  ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ h' : ∀ z, (C (e z)).needsLetters (a (e z)),
    ∀ v : ∀ z, (C (e z)).lettersOf (a (e z)) (main (e z)) (h' z),
      Num Δ (fun z => (v z).val) →
      Num Δ (fun z => bit (v z ∈
        ((((C (e z)).simpleSlots (main (e z))).optional (a (e z))).read (h' z) (l (e z))).val))

theorem VisibleLabel.subset (l : ∀ i, (((C i).simpleSlots (main i)).pieces (a i)).I)
    (vis : VisibleLabel Γ C main a l) :
    VisibleSubset Γ (n := fun i => (C i).letterCount (a i) (main i) (hl i))
      (fun i => ((((C i).simpleSlots (main i)).optional (a i)).read (hl i) (l i)).val) :=
  fun e r v hv => vis e r (fun z => hl (e z)) v hv

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

end
