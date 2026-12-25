module

public import Isomorphism.LogSquared.CoordinateRAM.Outside
public import Isomorphism.LogSquared.CoordinateRAM.Flag
public import GIReduce.LogSquared.Coordinates.Unselected

@[expose] public section

/-! # Reduce both moving obligations to successful cross-characteristic trials -/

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

def LineCounts : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob),
    ChartData Γ y → ∀ a : ∀ b, (y b).D.activeSlots,
    Spectral.At Γ (fun b => (y b).D.activeRows) a →
    ∀ f : ∀ b, refineSlot (y b).D (a b) = true,
    Num Γ (fun b => (selectedLines (y b).D (a b) (y b).covers (y b).main (f b)).val.length)

theorem localCounts (counts : LineCounts) : LocalCounts := by
  intro α Γ y h a ha plain
  let L := fun b => refineSlot (y b).D (a b) = true
  apply ChiefScan.Layers.Axes.branch (P := L)
    (extraFlag (layers h) a ha (fun b => (y b).main) h.scale plain)
  · let e := @Subtype.val α L
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    apply (counts _ (h.pull _ inc) (fun z => a (e z)) (ha.weaken inc) (fun z => z.property)).congr
    intro z
    unfold Physical.localCount
    rw [dite_eq_left z.property]
  · apply (Num.const _ 1).congr
    intro z
    unfold Physical.localCount
    rw [dite_eq_right z.property]

def LineMotion : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob),
    ChartData Γ y → Widths Γ y → ∀ (g : ∀ b, (y b).N.G),
    Scan.Table Γ (fun b => (y b).act (g b)) → ∀ (i j : ∀ b, Index (y b)),
    Num Γ (fun b => (i b).val) → Num Γ (fun b => (j b).val) →
    ∀ a : ∀ b, (y b).D.activeSlots, Spectral.At Γ (fun b => (y b).D.activeRows) a →
    (∀ b, refineSlot (y b).D (Physical.first (y b).D (a b)) = true) →
    Num Γ (fun b => bit (matchesAt (y b) (g b) (i b) (j b) (a b)))

theorem outside (motion : LineMotion) : Outside := by
  intro α Γ y h w g hg i j hi hj a ha plain
  let r := fun b => Physical.first (y b).D (a b)
  have hr := (orbitData (layers h) a ha).1
  let L := fun b => refineSlot (y b).D (r b) = true
  apply ChiefScan.Layers.Axes.branch (P := L) (extraFlag (layers h) r hr
    (fun b => (y b).main) h.scale (fun b => Physical.firstPlain _ _ (plain b)))
  · let e := @Subtype.val α L
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    exact motion _ (h.pull _ inc) (w.pull _ inc) (fun z => g (e z)) (Word.reindex hg e)
      (fun z => i (e z)) (fun z => j (e z)) (hi.reindex e) (hj.reindex e)
      (fun z => a (e z)) (ha.weaken inc) (fun z => z.property)
  · apply (Num.const _ 1).congr
    intro z
    exact (bit_true (Physical.unselected _ _ _ _ _ _ _ (plain z.val) z.property)).symm

theorem recover_flagged (counts : LineCounts) (motion : LineMotion) (f : FixedVisible) :
    Renders := recover_outside (localCounts counts) (outside motion) f

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
