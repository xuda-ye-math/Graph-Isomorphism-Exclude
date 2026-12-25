module

public import Isomorphism.LogSquared.CoordinateRAM.PointTag
public import Isomorphism.LogSquared.CoordinateRAM.PointLocal

@[expose] public section

/-! # Computable motion tests from slot and tag readings -/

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

theorem sameAxis (x : PointBoard) (i j : x.Site) :
    x.follows 1 i j ↔ i.val = j.val := by
  change x.positions.get i = x.positions.get j ↔ _
  rw [x.D.positionOrder.distinct.get_inj_iff,Fin.ext_iff]

variable {y : α → ChiefJob} (h : ChartData Γ y)
    (g : ∀ i, (y i).N.G) (hg : Scan.Table Γ (fun i => (y i).act (g i)))
    (a : ∀ i, (y i).D.activeSlots) (ha : Spectral.At Γ (fun i => (y i).D.activeRows) a)

include h hg ha in
theorem readMatch (b : ∀ i, (y i).D.activeSlots)
    (hb : Spectral.At Γ (fun i => (y i).D.activeRows) b)
    (s u : α → ℕ) (hs : Num Γ s) (hu : Num Γ u)
    (P : α → Prop)
    (e : ∀ i, RowPoints.Match (C := (y i).D) (g i) (a i) (b i) (s i) (u i) (P i)) :
    Num Γ (fun i => bit (P i)) := by
  choose t step test using e
  have ht := tagRead h g hg a ha s t hs step
  obtain ⟨j,hj,ej⟩ := rootRead h g hg a ha
  obtain ⟨k,hk,ek⟩ := hb
  apply (bit_and (bit_eq_num hj hk) (bit_eq_num ht hu)).congr
  intro i
  apply congrArg bit
  apply propext
  rw [test i,← Fin.ext_iff,← (y i).D.activeRows_spec.nodup.get_inj_iff,ej,ek]

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
