module

public import Isomorphism.LogSquared.CoordinateRAM.ChosenWidth
public import Isomorphism.Enumeration.Chief.Rows.Axes

@[expose] public section

/-! # Read a subset radix from the two displayed lists of the active factor -/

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

variable [∀ i, Nontrivial (M i).V]
include h ha
theorem radixRead (nd : Num Γ d) :
    Num Γ (fun i => (Physical.active (C i) (a i)).count) := by
  let L := fun i => compress (C i) (a i)
  apply Layers.Axes.branch (P := L) (compression h a ha)
  · let e := @Subtype.val α L
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    apply (labelCount (h.weaken inc) (fun z => a (e z)) (ha.weaken inc)
      (nd.reindex e) (fun z => z.property)).congr
    intro z
    have hz : compress (C z.val) (a z.val) := z.property
    unfold Physical.active
    rw [dite_eq_left hz]
    exact (Binary.labels_length _ _).symm
  · apply (Num.const _ 1).congr
    intro z
    have hz : ¬compress (C z.val) (a z.val) := z.property
    unfold Physical.active
    rw [dite_eq_right hz]
    rfl

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
