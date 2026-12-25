module

public import Isomorphism.LogSquared.CoordinateRAM.PointLifts

@[expose] public section

/-! # Price the ordered labels and the exact factorial bound of a light slot -/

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

theorem factorialBound {m k : ℕ} (h : k ≤ Cutoff.threshold m) :
    k.factorial ≤ (m+2)^770 := by
  have ht := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := k)).le k
  rw [← pow_mul,← pow_two] at ht
  have f := (Nat.factorial_le_pow k).trans ht
  have hq := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_le_pow_left h 2)
  have hp : 0 < Cutoff.slots m := lt_of_lt_of_le (by decide : 0 < 64) (le_max_left _ _)
  exact (f.trans hq).trans ((Nat.le_mul_of_pos_left _ hp).trans (Row.light_domain m))

theorem labelSize (v : ChiefJob) (k : Index v) (b : v.D.activeSlots) (hb : compress v.D b) :
    Fintype.card (Atoms.Label (Physical.retained v.D v.covers v.main k b hb)) =
      ((Physical.count v.D b hb).choose (Physical.width v.D b hb))^4 := by
  rw [Atoms.label_card,Fintype.card_fin]
  have eq : ∀ j, (Physical.retained v.D v.covers v.main k b hb j).card =
      Physical.width v.D b hb := by
    intro j
    obtain ⟨i,_,hi⟩ := Physical.subsetAt v.D v.covers v.main b hb k j
    rw [hi]
    exact (Finset.mem_powersetCard.mp ((Physical.masks v.D b hb).get i).property).2
  simp only [eq,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

include h ha in
theorem labelSizeNum (r : ∀ i, Index (y i)) :
    Num Γ (fun i => Fintype.card (Atoms.Label
      (Physical.retained (y i).D (y i).covers (y i).main (r i) (a i) (hc i)))) := by
  exact (Cap.fixed_power (labelCount (layers h) a ha h.degree hc) 4).congr
    fun i => (labelSize (y i) (r i) (a i) (hc i)).symm

include h ha in
theorem limitNum (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))
    (hl : ∀ i, (rankedRow r i).size (a i) (hc i) ≤ Cutoff.threshold (y i).N.action.weight) :
    Num Γ (fun i => Support.limit
      (Physical.retained (y i).D (y i).covers (y i).main (r i) (a i) (hc i))) := by
  have bound := Cap.fixed_power ((weight_num h).add (Num.const Γ 2)) 770
  have t := GI.RAM.First.Affine.Chart.Locate.Branch.factorial bound (unionSize h r hr a ha hc)
  exact (Num.const Γ 2).mul (t.congr fun i => min_eq_right (factorialBound (hl i)))

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
