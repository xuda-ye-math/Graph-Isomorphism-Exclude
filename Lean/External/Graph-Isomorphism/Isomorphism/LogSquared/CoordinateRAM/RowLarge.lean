module

public import Isomorphism.LogSquared.CoordinateRAM.RowUnion

@[expose] public section

/-! # The exact large-position flag for the row at a given rank -/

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

open GI.RAM.First.Quartic.Inflation.Affine GI.Vector.Source
variable (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))
    (a : ∀ i, (y i).D.activeSlots) (ha : Spectral.At Γ (fun i => (y i).D.activeRows) a)
    (hl : ∀ i, compress (y i).D (a i))

include h hr ha

include hl in
theorem largeWhenCompressed :
    Num Γ (fun i => bit ((GI.LogSquared.Coordinates.Native.original (y i).D (y i).covers (y i).main (atRow (y i) (r i))).large
      (a i))) := by
  have u := (unionSize h r hr a ha hl).add (Num.const Γ 2)
  apply (bit_isZero ((threshold_num h).sub u)).congr
  intro i
  apply congrArg bit
  apply propext
  rw [Nat.sub_eq_zero_iff_le]
  exact ⟨fun t => ⟨hl i,t⟩,fun ⟨_,t⟩ => t⟩

theorem largeAt :
    Num Γ (fun i => bit ((GI.LogSquared.Coordinates.Native.original (y i).D (y i).covers (y i).main (atRow (y i) (r i))).large
      (a i))) := by
  let L := fun b => compress (y b).D (a b)
  apply ChiefScan.Layers.Axes.branch (P := L) (compression (layers h) a ha)
  · let e := @Subtype.val α L
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    exact largeWhenCompressed (h.pull e inc) (fun b => r (e b)) (hr.weaken inc)
      (fun b => a (e b)) (ha.weaken inc) (fun b => b.property)
  apply (Num.const _ 0).congr
  intro z
  symm
  apply bit_false
  rintro ⟨hc,_⟩
  exact z.property hc

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
