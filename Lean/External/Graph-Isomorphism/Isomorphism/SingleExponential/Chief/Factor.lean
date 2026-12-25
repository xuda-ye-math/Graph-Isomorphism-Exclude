module

public import GIReduce.Table.SingleExponential.Factor
public import Isomorphism.Enumeration.Chief.Frame
public import Isomorphism.First.Quartic.Ordinary.Order.Width

@[expose] public section

/-!
# The binary order test and the original natural coordinates

The two products are read from stabilizer chains upstairs and in the
displayed kernel. The comparison shifts one binary word. Recognition
uses exactly these generators in the given numbering.
-/

noncomputable section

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

variable (a : ∀ i, (C i).activeSlots) (ha : Spectral.At Γ (fun i => (C i).activeRows) a)

open GI.Quartic.Large.Linear.Engine.Order GI.RAM.First.Affine.Chart.Letters

include h ha

theorem factorWords : PermList Γ (fun i =>
    ((C i).factorLow (a i)).map ((u i).comp ((C i).upperSection (a i)).subtype)) := by
  let k := fun i => (C i).activeRead.symm (a i)
  obtain ⟨hj,hk⟩ := h.activeCells a ha
  have hl := h.activeDenominator (fun i => (k i).1) hj (fun i => (k i).2) hk
  apply Word.congr hl
  intro i
  apply congrArg (Codec.permutation _).list.put
  dsimp only
  erw [Frame.Chief.activeDenominator,List.map_map]
  rfl

theorem factorOrder : Num Γ (fun i => Nat.clog 2 (Nat.card ((C i).movingType (a i)))) := by
  let V := fun i => Descent.View.numberedSubgroup ((C i).upperSection (a i))
  let b := fun i => (C i).factorLow (a i)
  let s := fun i => (C i).upperGenerators (a i)
  have hn : Num Γ (fun i => (V i).n) :=
    h.data.degree.congr fun i => (h.view i).size.symm
  have hb := binary_order V b hn (Word.congr (h.factorWords a ha) fun i =>
    (h.view i).numberedSubgroup_list _ (b i))
  have hs := binary_order V s hn (Word.congr (h.upperWords a ha) fun i =>
    (h.view i).numberedSubgroup_list _ (s i))
  have hle (i) : listGroup (b i) ≤ listGroup (s i) :=
    le_top.trans ((C i).upperGenerators_top (a i)).ge
  apply (threshold V b s hn hle hb hs).congr
  intro i
  dsimp only [s,b]
  rw [(V i).D.order_eq,(V i).D.order_eq,(C i).upperGenerators_top,(C i).factorLow_eq,
    Subgroup.card_top,← ((C i).upperRead (a i)).ker.card_mul_index,
    Nat.mul_div_cancel_left _ Nat.card_pos,Subgroup.index_ker,(C i).moving_card]

variable (nd : Num Γ d)
include nd

theorem hasLetters : Num Γ (fun i => bit ((C i).needsLetters (a i))) := by
  apply ((letterCut nd).iteLt (h.factorOrder a ha) (Num.const _ 1) (Num.const _ 0)).congr
  intro i
  rw [Frame.Chief.needsLetters,← Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
  split
  · exact (bit_true ‹_›).symm
  · exact (bit_false ‹_›).symm

variable (main : ∀ _ : α, GI.CFSG.Factors) (hl : ∀ i, (C i).needsLetters (a i))

abbrev factorFrame (i : α) : GI.RAM.First.Affine.Chart.Letters.Frame where
  s := Fintype.card (P i)
  d := d i
  A := (C i).upperSection (a i)
  T := (C i).movingType (a i)
  eqT := (C i).factorEq (a i)
  p := (C i).factorPresentation (a i) (main i) (hl i)
  hit := (C i).factorHit (a i) (main i) (hl i)

theorem factorReady : Ready Γ (factorFrame a main hl) := by
  apply ready Locate.candidatesComputer _ (fun _ => rfl)
    (fun i => (C i).factorHit_eq (a i) (main i) (hl i))
    (h.data.degree.congr fun i => (h.view i).size.symm) nd
  · apply Word.congr (h.upperWords a ha)
    intro i
    exact (h.view i).numberedSubgroup_list _ ((C i).upperGenerators (a i))
  apply Word.congr (h.factorWords a ha)
  intro i
  exact (h.view i).numberedSubgroup_list _ ((C i).factorLow (a i))

theorem factorLetters :
    Num Γ (fun i => (C i).letterCount (a i) (main i) (hl i)) :=
  (h.factorReady a ha nd main hl).count

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers
