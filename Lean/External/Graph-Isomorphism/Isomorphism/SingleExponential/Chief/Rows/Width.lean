module

public import Isomorphism.SingleExponential.Chief.Complement
public import GITheory.Bound.SingleExponential.Scale
public import Isomorphism.Enumeration.Chief.Active.Width

@[expose] public section

/-!
# Reading the least admissible width

Each candidate from zero to the natural degree receives two numerical
tests and one projector test. Counting masks of a given weight supplies
the binomial coefficient. Both that scan and the capped power of two
are bounded by the allowed work scale.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (main : GI.CFSG.Factors)
    (i : C.activeSlots) (hi : C.needsLetters i)

theorem binary_single : 2 ^ C.letterCount i main hi ≤ GI.SingleExponential.workScale d :=
  Nat.pow_le_pow_right (by decide) (C.letterSize i main hi).2

end GI.Vector.Affine.Frame.Chief

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open GI.RAM.First.Affine.Chart
open scoped Classical

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)
    [∀ i, Nontrivial (M i).V]

variable (a : ∀ i, (C i).activeSlots) (ha : Spectral.At Γ (fun i => (C i).activeRows) a)

open GI.SingleExponential GI.FiniteAlgebra Module

variable (nd : Num Γ d) (hw : Num Γ (fun i => workScale (d i)))
    (main : ∀ _ : α, GI.CFSG.Factors) (hl : ∀ i, (C i).needsLetters (a i))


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
    VisibleSubset Γ (fun i => Frame.Chief.firstLetters (hle i)) := by
  intro β Δ e r v hv
  apply (bit_not (leNum (ht.weaken r) hv)).congr
  intro z
  rw [Frame.Chief.firstLetters_mem,not_le]

include h ha nd hw

theorem eligibleWidthAt (t : α → ℕ) (ht : Num Γ t)
    (hle : ∀ i, t i ≤ (C i).letterCount (a i) (main i) (hl i)) :
    Num Γ (fun i => bit (((C i).alternatingSlot (main i) (a i) (hl i)).eligible (t i))) := by
  have hn := h.factorLetters a ha nd main hl
  have hchoose := (Masks.count hn hw
    (fun i => (C i).binary_single (main i) (a i) (hl i)) ht).congr fun _ =>
      GI.Vector.Coordinates.Decompose.Effective.Binary.labels_length _ _
  have hpow : Num Γ (fun i => 2 ^ t i) := (Cap.capped hw ht).congr fun i =>
    min_eq_right ((Nat.pow_le_pow_right (by decide) (hle i)).trans
      ((C i).binary_single (main i) (a i) (hl i)))
  have hcost := leNum (hpow.mul hchoose) (Cap.fixed_power (h.activeDegree a ha) 32)
  have htest := h.fixedTest a ha nd main hl
    (fun i => Frame.Chief.firstLetters (hle i)) (firstVisible ht hle)
  apply (bit_and (validWidth ht hn) (bit_and hcost htest)).congr
  intro i
  exact congrArg bit (propext ((C i).eligible_iff (main i) (a i) (hl i) (hle i)).symm)

theorem chosenWidthAt : Num Γ (fun i => (C i).chosenWidth (main i) (a i) (hl i)) := by
  let n := fun i => (C i).letterCount (a i) (main i) (hl i) + 1
  let w : ∀ i, Fin (n i) := fun i => ⟨_,Nat.lt_succ_of_le
    ((C i).chosenWidth_le (main i) (a i) (hl i))⟩
  let test := fun i (j : Fin (n i)) =>
    ((C i).alternatingSlot (main i) (a i) (hl i)).eligible j.val
  have hn : Num Γ n := (h.factorLetters a ha nd main hl).add (Num.const _ 1)
  have ht := (h.liftFin n).eligibleWidthAt (fun z => a z.1) (ha.liftFin n)
    (nd.liftFin n) (hw.liftFin n)
    (fun z => main z.1) (fun z => hl z.1)
    (fun z => z.2.val) (Num.finIndex _ _) (fun z => Nat.le_of_lt_succ z.2.isLt)
  exact firstFin (p := test) hn ht w
    (fun i => ((C i).alternatingSlot (main i) (a i) (hl i)).chosen)
    (fun i _ => (C i).earlier_not_eligible (main i) (a i) (hl i))

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

end
