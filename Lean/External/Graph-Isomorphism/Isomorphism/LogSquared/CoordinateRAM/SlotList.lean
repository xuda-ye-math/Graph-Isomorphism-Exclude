module

public import Isomorphism.LogSquared.CoordinateRAM.QuotientInverses
public import Isomorphism.LogSquared.CoordinateRAM.SeedList
public import GIReduce.LogSquared.Coordinates.SlotSeed

@[expose] public section

/-! # A readable linear seed suffices for the ordered fourth-power list -/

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

open GI.FiniteAlgebra Module GI.RAM.Quartic.Elimination

variable [∀ i, Nontrivial (M i).V]
include h ha main hp plain

theorem slotList (c : ∀ _ : α, CoverFacts)
    (f : ∀ i, refineSlot (C i) (a i) = true) (tag : ∀ i, (chosenAnswer (C i) (a i) (f i)).2 = .sl)
    (hx : TensorPlay.Entries Γ (fun i => (C i).scalarBasis)
      (fun i => SlotFrame.display (C i) (a i)) (fun i => slotSeed (C i) (a i) (c i) (main i) (f i))) :
    TensorPlay.PairedList Γ (fun i => (C i).scalarBasis) (fun i => SlotFrame.display (C i) (a i))
      (fun i => (selectedLines (C i) (a i) (c i) (main i) (f i)).val) := by
  have size := slotDim h a ha
  exact TensorPlay.seedList (s := fun i => (C i).activeGenerators (a i))
    (b := fun i => SlotFrame.display (C i) (a i))
    (π := fun i => ((C i).movingAut (a i)).rangeRestrict)
    (u := fun i => (u i).comp ((C i).slotFix (a i)).subtype)
    (Q := fun i => SlotFrame.projective (C i) (a i) (main i))
    (cap := fun i => (SlotFrame.size (C i) (a i))^42)
    (t := fun i => (selectedLines (C i) (a i) (c i) (main i) (f i)).val)
    (x := fun i => slotSeed (C i) (a i) (c i) (main i) (f i))
    (h.data.scalarBasis C) size h.data.degree (quotientInverses h a ha main hp plain)
    (@hx) (h.activeGens a ha) (Cap.fixed_power size 42)
    (fun i => slot_seed (C i) (a i) (c i) (main i) (f i) (tag i))

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
