module

public import Isomorphism.LogSquared.CoordinateRAM.IndexOrder
public import Isomorphism.LogSquared.CoordinateRAM.Alternating

@[expose] public section

/-! # Read the order and a faithful action on the uncompressed branch -/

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

include h ha hp main plain
theorem smallView :
    Num Γ (fun i => Nat.card ((C i).upperRead (a i)).range) ∧
    ∃ k : α → ℕ, ∃ f : ∀ i, (C i).movingType (a i) →* Perm (k i),
      Num Γ k ∧ (∀ i, Function.Injective (f i)) ∧
      PermList Γ (fun i => (generators (C i) (a i)).map (f i)) := by
  let V := fun i => Descent.View.numberedSubgroup ((C i).upperSection (a i))
  let s := fun i => (C i).upperGenerators (a i)
  let t := fun i => (C i).factorLow (a i)
  let φ := fun i => (C i).upperRead (a i)
  have hn : Num Γ (fun i => (V i).n) :=
    h.data.degree.congr fun i => (h.view i).size.symm
  have hg : PermList Γ (fun i => (s i).map (V i).act) :=
    Word.congr (h.upperWords a ha) fun i => (h.view i).numberedSubgroup_list _ (s i)
  have hu : PermList Γ (fun i => (t i).map (V i).act) :=
    Word.congr (h.factorWords a ha) fun i => (h.view i).numberedSubgroup_list _ (t i)
  have hs := fun i => (C i).upperGenerators_top (a i)
  have ht := fun i => (C i).factorLow_eq (a i)
  have hφ := fun i => (C i).upperRead_onto (a i)
  refine ⟨?_,presented V s hs φ hφ t ht hn hg hu⟩
  obtain ⟨b,hb,cap⟩ := letterAllowance hp
  have hc : ∀ i, Nat.card ((C i).movingType (a i)) ≤ b i :=
    fun i => (le_of_not_gt (listable (C i) (a i) (main i) (plain i))).trans (cap i)
  exact (boundedBinary (quotientOrder V s hs φ hφ t ht hn hg hu) hb hc).congr
    fun i => (C i).moving_card (a i)

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
