module

public import Isomorphism.LogSquared.LightRAM.Pairing

@[expose] public section

/-! # Test admissibility and transport all three components of a row -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula First First.Image First.Quartic.Inflation
open First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed
open GI.Position.Equalizer EqualizerRAM GI.RAM.ShortRead Coupling
open GI.RAM.SingleExponential.Subset

open GI.RAM.QuarticProjection GI.RAM.First.Quartic.LabelScheme
open GI.Position.BudgetTest Mixed.Cover

namespace Rows

private theorem leBit {α : Type} {Γ : Formula.Context α} {n m : α → ℕ}
    (a : Num Γ n) (b : Num Γ m) : Num Γ (fun i => bit (n i ≤ m i)) := by
  apply (a.iteLe b (Num.const _ 1) (Num.const _ 0)).congr
  intro i
  by_cases e : n i ≤ m i
  · rw [ite_eq_left e,bit_true e]
  · rw [ite_eq_right e,bit_false e]

theorem validBit {aux : GI.RAM.Auxiliary.SingleExponential.Solver} {α : Type} {Γ : Formula.Context α} {b : α → RowCut}
    (h : View aux Γ b) (r : ∀ i, (b i).rowType)
    (hr : Word Γ (fun i => (b i).rowWord (r i))) :
    Num Γ (fun i => bit (Admissible (Nat.card (b i).I) (b i).x.B.t (r i))) := by
  obtain ⟨p,u,v⟩ := LightRAM.Budget.unpack hr
  have first := Shown.card p
  have pos := leBit (Num.const _ 1) first
  have a := leBit first h.visible.panel.input.masks.parameter
  have c := leBit (Shown.card u) (Num.const _ 1)
  have d := leBit (Shown.card v) (quota h)
  apply (bit_and pos (bit_and a (bit_and c d))).congr
  intro i
  exact congrArg bit (propext (by
    rw [Admissible,← Finset.card_pos,(b i).x.N.R.listed_length (b i).I]
    rfl))

private theorem member (b : RowCut) (I : Finset b.I) (g : b.eligible) (j : Fin b.panel.n) :
    j ∈ b.panel.image ((subsets b.testMap).act I g) ↔
      Ordered.outer b.testMap b.panel.d g j ∈ b.panel.image I := by
  erw [Board.member,Board.member]
  exact (subsets_mem b.testMap I g _).trans (by
    exact iff_of_eq (congrArg (fun z => z ∈ I) (Ordered.outer_apply b.testMap b.panel.d g j).symm))

open GI.RAM.Auxiliary.SingleExponential
variable {aux : Solver} {α : Type} {Γ : Formula.Context α} {b : α → RowCut}

theorem moved (h : View aux Γ b) {I : ∀ i, Finset (b i).I}
    (hi : Shown Γ (fun i => (b i).panel) I)
    (g : ∀ i, (b i).eligible) (hg : Scan.Table Γ (fun i => (b i).perm (g i))) :
    Shown Γ (fun i => (b i).panel) (fun i => (subsets (b i).testMap).act (I i) (g i)) := by
  let n := fun i => (b i).panel.n
  have sz := Shown.size hi
  apply Listed.Spread.encode sz
  apply SetWord.make sz
  have act := ((h.restrictAction g hg).liftFin n).apply (j := Sigma.snd) (Num.finIndex Γ n)
  have mem := ((Shown.slots hi).liftFin n).mem
    (fun z => Ordered.outer (b z.1).testMap (b z.1).panel.d (g z.1) z.2) act
  exact mem.congr fun z => congrArg bit (propext (member _ _ _ _).symm)

theorem carry (h : View aux Γ b) (r : ∀ i, (b i).rowType)
    (hr : Word Γ (fun i => (b i).rowWord (r i)))
    (g : ∀ i, (b i).eligible) (hg : Scan.Table Γ (fun i => (b i).perm (g i))) :
    Word Γ (fun i => (b i).rowWord ((BudgetTest.action (b i).testMap).act (r i) (g i))) := by
  obtain ⟨p,u,v⟩ := LightRAM.Budget.unpack hr
  exact LightRAM.Budget.pack (b := b)
    (r := fun i => (BudgetTest.action (b i).testMap).act (r i) (g i))
    (moved h p g hg) (moved h u g hg) (moved h v g hg)

end Rows

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
