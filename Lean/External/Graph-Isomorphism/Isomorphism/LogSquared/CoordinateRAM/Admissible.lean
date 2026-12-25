module

public import Isomorphism.LogSquared.CoordinateRAM.Complement
public import Isomorphism.LogSquared.CoordinateRAM.Binomial
public import GIReduce.LogSquared.Coordinates.WidthTest
public import Isomorphism.SingleExponential.Chief.Rows.Width

@[expose] public section

/-! # Test a proposed width without scanning the ambient power set -/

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
variable (nd : Num Γ d) (hl : ∀ i, compress (C i) (a i))

open GI.Vector.Affine
variable [∀ i, Nontrivial (M i).V]

open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

private theorem leNum {s n : α → ℕ} (hs : Num Γ s) (hn : Num Γ n) :
    Num Γ (fun i => bit (s i ≤ n i)) :=
  (bit_isZero (hs.sub hn)).congr fun _ => congrArg bit (propext Nat.sub_eq_zero_iff_le)

private theorem validWidth {t n : α → ℕ} (ht : Num Γ t) (hn : Num Γ n) :
    Num Γ (fun i => bit (t i = n i ∨ t i + 5 ≤ n i)) := by
  have he := bit_eq_num ht hn
  have hl := leNum (ht.add (Num.const Γ 5)) hn
  apply (bit_not (bit_and (bit_not he) (bit_not hl))).congr
  intro i
  exact congrArg bit (propext (by tauto))

private theorem firstVisible {t n : α → ℕ} (ht : Num Γ t) (hle : ∀ i, t i ≤ n i) :
    Layers.VisibleSubset Γ (fun i => Frame.Chief.firstLetters (hle i)) := by
  intro β Δ e r v hv
  apply (bit_not (leNum (ht.weaken r) hv)).congr
  intro z
  rw [Frame.Chief.firstLetters_mem,not_le]

include h ha nd
theorem admissible (t : α → ℕ) (ht : Num Γ t)
    (hle : ∀ i, t i ≤ Physical.count (C i) (a i) (hl i)) :
    Num Γ (fun i => bit ((alternatingSlot (C i) (a i) (hl i)).eligible (t i))) := by
  have hn := letterCount h a ha nd hl
  have hcost := widthPrice hn ht (Cap.fixed_power (h.activeDegree a ha) 32) hle
  have htest := fixedTest h a ha nd hl
    (fun i => Frame.Chief.firstLetters (hle i)) (firstVisible ht hle)
  apply (bit_and (validWidth ht hn) (bit_and hcost htest)).congr
  intro i
  exact congrArg bit (propext (Physical.eligible (C i) (a i) (hl i) (hle i)).symm)

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
