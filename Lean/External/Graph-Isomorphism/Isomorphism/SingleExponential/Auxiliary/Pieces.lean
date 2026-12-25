module

public import Isomorphism.SingleExponential.Auxiliary.Sheet
public import Isomorphism.SingleExponential.Auxiliary.Masks

@[expose] public section

/-!
# Building a product coset from a saved complement reply

The representative in the first coordinate is a recorded transversal
element. The generator list uses the source-row kernel. The row test
discards precisely the entries whose representative moves elsewhere.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Mixed

open Formula First First.Image First.Quartic.Inflation
open First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed Prime Cut
open GI.Position.Equalizer EqualizerRAM GI.RAM.ShortRead Coupling
open GI.RAM.SingleExponential.Subset

open GI.Position.BudgetTest

namespace Rows

variable {α : Type} {Γ : Formula.Context α} {b : α → Batch}

theorem attachWord (h : View Γ b) (l : ∀ i, List (b i).eligible)
    (hl : PermList Γ (fun i => (l i).map (b i).perm))
    (g : ∀ i, (b i).eligible) (hg : Scan.Table Γ (fun i => (b i).perm (g i)))
    (a : ∀ i, Option (GeneratorCoset (Pairing.T (b i))))
    (ha : Word Γ (fun i => Pullback.reply (Pairing.v (b i)) (a i))) :
    Word Γ (fun i => Pullback.reply (Pairing.u (b i)) (attach (l i) (g i) (a i))) := by
  let c := fun i => (a i).getD ⟨[],1⟩
  have n := h.visible.total
  obtain ⟨hs,hr⟩ := Pullback.parts (fun i => Pairing.v (b i)) c n
    (Pullback.content (fun i => Pairing.v (b i)) a n ha)
  have list := Product.generators (fun i => (b i).perm) (fun i => Pairing.v (b i))
    (fun i => Pairing.u (b i)) (fun i => Pairing.left (b i)) (fun i => Pairing.right (b i))
    l (fun i => (c i).generators) hl hs
  have rep : Scan.Table Γ (fun i => Pairing.u (b i) (g i,(c i).rep)) :=
    Word.congr (hr.mul hg n) fun i =>
      congrArg (Codec.permutation _).put (Pairing.table (b i) (g i) (c i).rep).symm
  apply (ha.iteTop ((Word.bit _ true).append (Word.append list rep)) (Word.bit _ false)).congr
  intro i
  dsimp only [c]
  cases a i <;> rfl

theorem pieceWord (h : View Γ b) (r t : ∀ i, (b i).rowType)
    (hr : Word Γ (fun i => (b i).rowWord (r i)))
    (ht : Word Γ (fun i => (b i).rowWord (t i)))
    (l : ∀ i, List (b i).eligible)
    (hl : PermList Γ (fun i => (l i).map (b i).perm))
    (q : ∀ i, (b i).taskType) (hq : Word Γ (fun i => (b i).taskWord (q i)))
    (a : ∀ i, Option (GeneratorCoset (Pairing.T (b i))))
    (ha : Word Γ (fun i => Pullback.reply (Pairing.v (b i)) (a i))) :
    Word Γ (fun i => Pullback.reply (Pairing.u (b i))
      (piece (b i).testMap (r i) (t i) (l i) (q i,a i))) := by
  obtain ⟨p,hg⟩ := Cut.Budget.read hq
  have hit := Cut.Budget.equal p ht
  have dest := Cut.Budget.equal (carry h r hr (fun i => (q i).2) hg) ht
  have w := attachWord h l hl (fun i => (q i).2) hg a ha
  apply (Word.iteEq (bit_and hit dest) (Num.const _ 1) w (Word.bit _ false)).congr
  intro i
  dsimp only [piece]
  by_cases e : (q i).1 = t i ∧ (action (b i).testMap).act (r i) (q i).2 = t i
  · rw [bit_true e,ite_eq_left rfl,ite_eq_left e]
  · rw [bit_false e,ite_eq_right zero_ne_one,ite_eq_right e]
    rfl

end Rows
end GI.RAM.Auxiliary.SingleExponential.Mixed
