module

public import Isomorphism.Enumeration.Chief.Prices
public import Isomorphism.Quartic.Affine.Recognize.Candidates
public import GIMachine.Quartic.Affine.Recognize.Decode
public import GIMachine.First.Affine.Chart.Letters.Marker

@[expose] public section

/-!
# Computing the recognized alphabet

The recognition procedure receives the upper generators and the
projected kernel in the same numbering. Its three-cycle marker
determines the natural points and their order.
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

open GI.Enumeration GI.RAM.First.Affine.Chart.Letters

variable (nd : Num Γ d) (hw : Num Γ (fun i => workScale (d i)))
    (main : ∀ _ : α, GI.CFSG.Factors) (hl : ∀ i, (C i).needsLetters (a i))

abbrev letterFrame (i : α) : GI.RAM.First.Affine.Chart.Letters.Frame where
  s := Fintype.card (P i)
  d := d i
  A := (C i).upperSection (a i)
  T := (C i).movingType (a i)
  eqT := (C i).factorEq (a i)
  p := (C i).letterPresentation (a i) (main i) (hl i)
  hit := ((C i).letterPresentation (a i) (main i) (hl i)).search.hit

include h ha nd hw

theorem lettersReady : Ready Γ (letterFrame a main hl) := by
  apply ready Locate.candidatesComputer _ (fun _ => rfl) (fun _ => rfl)
    (h.data.degree.congr fun i => (h.view i).size.symm) nd
  · apply Word.congr (h.upperWords a ha)
    intro i
    exact (h.view i).numberedSubgroup_list _ ((C i).upperGenerators (a i))
  apply Word.congr (h.upperLow a ha hw)
  intro i
  exact (h.view i).numberedSubgroup_list _ ((C i).upperLow (a i))

theorem letterCount :
    Num Γ (fun i => (C i).letterCount (a i) (main i) (hl i)) :=
  (h.lettersReady a ha nd hw main hl).count

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

end
