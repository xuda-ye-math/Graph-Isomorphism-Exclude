module

public import Isomorphism.LogSquared.CoordinateRAM.PointHeavyFlag
public import Isomorphism.LogSquared.CoordinateRAM.PointCompare

@[expose] public section

/-! # Read the heavy mask at any selected position before naming the stabilizer -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open RowPoints
open scoped _root_.Classical

namespace PositionTape


namespace Branch
variable {b : α → Branch}

open GI.RAM.Quartic

def HeavyAt (Γ : Formula.Context α) (b : α → Branch) : Prop :=
  ∀ s : ∀ i, (b i).board.Site, Num Γ (fun i => (s i).val) →
    Num Γ (fun i => bit ((b i).board.isHeavy (s i)))

theorem readHeavy (h : Selected Γ b)
    (hc : ∀ a : ∀ i, (b i).z.C.activeSlots,
      Spectral.At Γ (fun i => (b i).z.slots) a →
      Num Γ (fun i => bit (compress (b i).z.C (a i))))
    (ht : Num Γ (fun i => Cutoff.threshold (b i).z.N.action.weight))
    (hw : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ a : ∀ i, (b (e i)).z.C.activeSlots,
      Spectral.At Δ (fun i => (b (e i)).z.slots) a →
      (∀ i, ¬compress (b (e i)).z.C (a i)) →
      Num Δ (fun i => weightAt (b (e i)).z.C (a i) (b (e i)).z.O)) :
    HeavyAt Γ b := by
  intro s hs
  let a := fun i => (b i).z.origin ((b i).position (s i))
  let P := fun i => ¬compress (b i).z.C (a i)
  let f := @Subtype.val α P
  have inc : Inclusion Γ (Γ.reindex f) f := ⟨id,fun _ _ => rfl⟩
  have addr := h.read s hs
  have plain := bit_not (hc a addr.slot)
  have v := hw inc (fun i => a (f i)) (addr.slot.weaken inc) (fun i => i.property)
  have isBig : Num (Γ.reindex f) (fun i => bit (Cutoff.threshold (b (f i)).z.N.action.weight ≤
      weightAt (b (f i)).z.C (a (f i)) (b (f i)).z.O)) :=
    (bit_isZero ((ht.weaken inc).sub v)).congr fun _ => congrArg bit (propext Nat.sub_eq_zero_iff_le)
  have q := PointBoard.guarded (P := P) (Q := fun i => Cutoff.threshold (b i).z.N.action.weight ≤
    weightAt (b i).z.C (a i) (b i).z.O) plain isBig
  apply (bit_and (bit_isZero addr.tag) q).congr
  intro i
  exact congrArg bit (propext ((b i).heavy_site (s i)).symm)

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
