module

public import Isomorphism.LogSquared.CoordinateRAM.BlockChoice

@[expose] public section

/-! # Assemble the three local block algorithms using the representative's flag -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Position.Batches GI.Vector.Source
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule


open GI.RAM.First.Quartic.Inflation.Affine GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical

variable {y : α → ChiefJob} (h : ChartData Γ y) (i : ∀ b, Index (y b))
    (hi : Num Γ (fun b => (i b).val))

variable (a : ∀ b, (y b).D.activeSlots)
    (ha : Spectral.At Γ (fun b => (y b).D.activeRows) a)

def ReadsCompressedBlocks : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    ∀ a : ∀ b, (y b).D.activeSlots, Spectral.At Γ (fun b => (y b).D.activeRows) a →
    (∀ b, compress (y b).D (a b)) → LocalBlock Γ (y := y) i a

def ReadsLineBlocks : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    ∀ a : ∀ b, (y b).D.activeSlots, Spectral.At Γ (fun b => (y b).D.activeRows) a →
    (∀ b, ¬compress (y b).D (a b)) →
    (∀ b, refineSlot (y b).D (Physical.first (y b).D (a b)) = true) →
    LocalBlock Γ (y := y) i a

include h hi ha in
theorem uncompressedBlocks (extra : ReadsLineBlocks) (hn : ∀ b, ¬compress (y b).D (a b)) :
    LocalBlock Γ (y := y) i a := by
  let r := fun b => Physical.first (y b).D (a b)
  have hr := (orbitData (layers h) a ha).1
  have hplain := fun b => Physical.firstPlain (y b).D (a b) (hn b)
  have chosen := extraFlag (layers h) r hr (fun b => (y b).main) h.scale hplain
  let L := fun b => refineSlot (y b).D (r b) = true
  apply blockCases (y := y) i a L chosen
  · let e := @Subtype.val α L
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    exact extra _ (h.pull _ inc) (fun z => i (e z)) (hi.reindex e)
      (fun z => a (e z)) (ha.weaken inc) (fun z => hn (e z)) (fun z => z.property)
  let e := @Subtype.val α (fun b => ¬L b)
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  exact blockIdentity (h.pull _ inc) (fun z => i (e z)) (fun z => a (e z))
    (fun z => hn (e z)) (fun z => z.property)

theorem readsLocal (small : ReadsCompressedBlocks) (extra : ReadsLineBlocks) :
    ReadsLocalBlocks := by
  intro α Γ y h i hi a ha
  let L := fun b => compress (y b).D (a b)
  apply blockCases (y := y) i a L (compression (layers h) a ha)
  · let e := @Subtype.val α L
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    exact small _ (h.pull _ inc) (fun z => i (e z)) (hi.reindex e)
      (fun z => a (e z)) (ha.weaken inc) (fun z => z.property)
  let e := @Subtype.val α (fun b => ¬L b)
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  exact uncompressedBlocks (h.pull _ inc) (fun z => i (e z)) (hi.reindex e)
    (fun z => a (e z)) (ha.weaken inc) extra (fun z => z.property)

theorem render_blocks (lines : ReadsLines) (small : ReadsCompressedBlocks)
    (extra : ReadsLineBlocks) : Renders :=
  render_local lines (readsLocal small extra)

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
