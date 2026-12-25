module

public import Isomorphism.LogSquared.CoordinateRAM.PointRule
public import Isomorphism.LogSquared.CoordinateRAM.PointJobs

@[expose] public section

/-! # Transport a positive tag at a fixed slot and preserve zero tags -/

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

variable {y : α → ChiefJob} (h : ChartData Γ y)
    (g : ∀ i, (y i).N.G) (hg : Scan.Table Γ (fun i => (y i).act (g i)))
    (a : ∀ i, (y i).D.activeSlots) (ha : Spectral.At Γ (fun i => (y i).D.activeRows) a)

include h hg ha

theorem tagRead (s t : α → ℕ) (hs : Num Γ s)
    (he : ∀ i, RowPoints.Change (C := (y i).D) (g i) (a i) (s i) (t i)) : Num Γ t := by
  let P := fun i => s i = 0
  apply cases_word (P := P) (bit_isZero hs)
  · apply Word.congr (Num.const _ 0)
    intro i
    dsimp only
    rw [(he i.val).1 i.property]
  let e := @Subtype.val α (fun i => ¬P i)
  let Δ := Γ.reindex e
  have inc : Inclusion Γ Δ e := ⟨id,fun _ _ => rfl⟩
  choose hc hf v src dst using fun i => (he (e i)).2 i.property
  have hv : Num Δ (fun i => (v i).val) := by
    apply ((hs.weaken inc).sub (Num.const Δ 1)).congr
    intro i
    rw [src i,Nat.add_sub_cancel]
  have z := h.pull e inc
  have hm := transportLetter (layers z) (fun i => a (e i)) (ha.weaken inc) z.degree hc
    (fun i => g (e i)) (Word.weaken hg inc) (fun i => a (e i)) (ha.weaken inc) hf hc v hv
  apply Word.congr (hm.add (Num.const Δ 1))
  intro i
  dsimp only [e] at *
  rw [dst i]

theorem rootRead :
    Spectral.At Γ (fun i => (y i).D.activeRows)
      (fun i => (y i).D.activePerm (g i)⁻¹ (a i)) := by
  apply (layers h).activePerm a ha (fun i => (g i)⁻¹)
  exact Word.congr (hg.inv h.data.degree) fun i =>
    congrArg (Codec.permutation _).put (map_inv (y i).act (g i)).symm

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
