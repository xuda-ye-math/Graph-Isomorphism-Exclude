module

public import Isomorphism.LogSquared.CoordinateRAM.UpperRepresentative
public import Isomorphism.LogSquared.CoordinateRAM.FirstWord
public import Isomorphism.LogSquared.CoordinateRAM.SlotRead
public import GIReduce.LogSquared.Coordinates.ListedImage

@[expose] public section

/-! # Read an inner action on the chief matrix algebra -/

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


variable {k : α → ℕ}
    (f : ∀ i, (C i).movingType (a i) →* Perm (k i))
    (inj : ∀ i, Function.Injective (f i)) (hk : Num Γ k)
    (hf : PermList Γ (fun i => (generators (C i) (a i)).map (f i)))

open GI.FiniteAlgebra Module GI.RAM.Quartic.Elimination
variable [∀ i, Nontrivial (M i).V]
include h ha main hp plain inj hk hf

theorem innerMatrix (t : ∀ i, (C i).movingType (a i))
    (ht : Scan.Table Γ (fun i => f i (t i))) :
    Word Γ (fun i => row (Coordinates.fromBasis (SlotFrame.frame (C i) (a i))).tests
      (((GI.LogSquared.Coordinates.Native.image (C i) (a i) (main i)).act
        (innerAction ((C i).movingAut_full (a i)) (t i))).toLinearMap)) := by
  obtain ⟨g,hg,eq⟩ := upperRepresentative h a ha f inj hk hf t ht
  let v := fun i => firstLift (C i) (a i) (((C i).movingAut (a i)).rangeRestrict (g i))
  have hv := firstWord h a ha main hp plain g hg
  have hx := slotPull h a ha (fun i => SlotFrame.lift (C i) (a i) (v i))
    ((h.activeImplementation a ha v hv).congr fun i =>
      congrArg (row (M i).coords.endomorphisms.tests)
        (SlotFrame.lift_read (C i) (a i) (v i)).symm)
  apply Word.congr hx
  intro i
  rw [← eq i]
  rfl

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
