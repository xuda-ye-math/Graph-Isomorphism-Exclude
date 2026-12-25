module

public import Isomorphism.LogSquared.ModelRAM.Pairing
public import GIReduce.LogSquared.Coordinates.ProjectSums

@[expose] public section

/-! # Represent a translation column by an explicit matrix word -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

namespace ColumnPlay

open GI.LogSquared.Coordinates.Native.Descent
open GI.LogSquared.Wide.Wire.ModelPlay
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Matrix Module
open scoped MatrixGroups

variable {B : α → Format} {m t j : α → ℕ}
    {v : ∀ i, Fin (t i) → (B i).K}

theorem scalarAt (s : Supply Γ B) (w : Line Γ B t v) (ht : Num Γ t) (hj : Num Γ j) :
    Scalar Γ B (fun i => item (v i) (j i)) := by
  let P := fun i => j i < t i
  have test : Num Γ (fun i => bit (P i)) := by
    apply (hj.iteLt ht (Num.const Γ 1) (Num.const Γ 0)).congr
    intro i
    by_cases h : P i
    · rw [bit_true h,ite_eq_left h]
    · rw [bit_false h,ite_eq_right h]
  apply cases_word test
  · have inc : Inclusion Γ (Γ.reindex (@Subtype.val α P)) Subtype.val := ⟨id,fun _ _ => rfl⟩
    have x : Line (Γ.reindex (@Subtype.val α P)) (fun i => B i.val)
        (fun i => t i.val) (fun i => v i.val) :=
      Word.weaken (w := fun i => packRow (B i).pack (v i)) w inc
    apply (x.get (fun i => ⟨_,i.property⟩) (hj.weaken inc)).congr
    intro i
    dsimp only [item]
    rw [dite_eq_left i.property]
  · apply (Word.reindex s.null (@Subtype.val α (fun i => ¬P i))).congr
    intro i
    dsimp only [Function.comp_apply,item]
    rw [dite_eq_right i.property]

theorem matrixEntry (s : Supply Γ B) (w : Line Γ B t v) (ht : Num Γ t) (hj : Num Γ j)
    {r k : α → ℕ} (hr : Num Γ r) (hk : Num Γ k) :
    Scalar Γ B (fun i => coefficient (v i) (j i) (r i) (k i)) := by
  have d := Word.iteEq hr hk s.unit s.null
  have a := scalarAt s w ht (hr.sub (hj.add (Num.const Γ 1)))
  apply (Word.iteEq hk hj (Word.iteLt hj hr a d) d).congr
  intro i
  simp only [coefficient]
  split_ifs <;> first | rfl | tauto

end ColumnPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
