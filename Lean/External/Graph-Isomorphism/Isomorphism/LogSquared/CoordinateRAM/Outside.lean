module

public import Isomorphism.LogSquared.CoordinateRAM.Compressed
public import Isomorphism.LogSquared.CoordinateRAM.LocalCount

@[expose] public section

/-! # Only uncompressed factors still require a motion procedure -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native
open GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical
variable {y : α → ChiefJob} (h : ChartData Γ y)

open GI.RAM.First.Quartic.Inflation.Affine
def Outside : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob),
    ChartData Γ y → Widths Γ y → ∀ (g : ∀ b, (y b).N.G),
    Scan.Table Γ (fun b => (y b).act (g b)) → ∀ (i j : ∀ b, Index (y b)),
    Num Γ (fun b => (i b).val) → Num Γ (fun b => (j b).val) →
    ∀ a : ∀ b, (y b).D.activeSlots, Spectral.At Γ (fun b => (y b).D.activeRows) a →
    (∀ b, ¬compress (y b).D (a b)) →
    Num Γ (fun b => bit (matchesAt (y b) (g b) (i b) (j b) (a b)))

theorem movingVisible (outside : Outside) : MovingVisible := by
  intro α Γ y h w g hg i j hi hj k hk
  let a := fun b => (y b).D.activeRows.get (k b)
  have ha : Spectral.At Γ (fun b => (y b).D.activeRows) a := ⟨k,hk,fun _ => rfl⟩
  let L := fun b => compress (y b).D (a b)
  apply ChiefScan.Layers.Axes.branch (P := L) (compression (layers h) a ha)
  · let e := @Subtype.val α L
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    exact compressed (h.pull _ inc) (w.pull _ inc) (fun z => i (e z)) (hi.reindex e)
      (fun z => a (e z)) (ha.weaken inc) (fun z => z.property)
      (fun z => j (e z)) (hj.reindex e) (fun z => g (e z)) (Word.reindex hg e)
  · let e := @Subtype.val α (fun b => ¬L b)
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    exact outside _ (h.pull _ inc) (w.pull _ inc) (fun z => g (e z)) (Word.reindex hg e)
      (fun z => i (e z)) (fun z => j (e z)) (hi.reindex e) (hj.reindex e)
      (fun z => a (e z)) (ha.weaken inc) (fun z => z.property)

theorem recover_outside (plain : LocalCounts) (test : Outside) (f : FixedVisible) :
    Renders := recover_local plain (movingVisible test) f

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
