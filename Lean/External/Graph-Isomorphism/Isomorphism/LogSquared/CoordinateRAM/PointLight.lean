module

public import Isomorphism.LogSquared.CoordinateRAM.PointCaps

@[expose] public section

/-! # Compute the order of the signed support group at every light block -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical

namespace JobTape
open GI.Position.Batches GI.Vector.Coordinates
open GI.RAM.First.Atom
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (a : ∀ i, (y i).D.activeSlots) (ha : Spectral.At Γ (fun i => (y i).D.activeRows) a)
    (hc : ∀ i, compress (y i).D (a i))

include h ha in
theorem seenLetters (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val)) :
    Support.Visible Γ (n := fun i => Physical.count (y i).D (a i) (hc i))
      (fun i => Physical.retained (y i).D (y i).covers (y i).main (r i) (a i) (hc i)) := by
  intro β Δ e inc j x hx
  have z := h.pull e inc
  exact retainedAt z (chartWidths z) (fun i => r (e i)) (hr.weaken inc)
    (fun i => a (e i)) (ha.weaken inc) (fun i => hc (e i))
    (fun _ => j) (Num.const Δ j.val) x hx

variable (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))
    (z : ∀ i, (frame (y i) (r i)).R.Light)
    (hz : Spectral.At Γ (fun i => (y i).D.activeRows) (fun i => (z i).val.val))

include h hr hz in
theorem lightRows :
    PermList Γ (fun i =>
      (Support.lifts ((rankedRow r i).sets (z i).val.val (z i).property)
        (Native.Row.ambient (C := (y i).D) (z i).val.val (z i).property)
        ((rankedRow r i).alphabetGens (z i)) ((rankedRow r i).alphabet_top (z i))).map
        Subtype.val) := by
  let b := fun i => (z i).val.val
  have c := fun i => (z i).property
  have small : ∀ i, (rankedRow r i).size (b i) (c i) ≤ Cutoff.threshold (y i).N.action.weight := by
    intro i
    exact le_trans (Nat.le_add_right _ 2) ((rankedRow r i).light (z i)).le
  exact Support.liftRows (n := fun i => Physical.count (y i).D (b i) (c i))
    (fun i => Physical.retained (y i).D (y i).covers (y i).main (r i) (b i) (c i))
    (fun i => Native.Row.ambient (C := (y i).D) (b i) (c i))
    (fun i => (rankedRow r i).alphabetGens (z i))
    (fun i => (rankedRow r i).alphabet_top (z i))
    (letterCount (layers h) b hz h.degree c) (seenLetters h b hz c r hr)
    (labelSizeNum h b hz c r) (alphabet h b hz c) (limitNum h b hz c r hr small)

theorem lightOrders : ReadsLightOrders := by
  intro α Γ y h _ r hr z hz
  apply Num.congr (lightRows h r hr z hz).count
  intro i
  rw [List.length_map,Support.lifts_length]

theorem spans : ReadsWidths := widths (localLengths lightOrders)

theorem recoverTables (p : ReadsProducts) (o : ReadsObserved) : Renders :=
  recover spans p o

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
