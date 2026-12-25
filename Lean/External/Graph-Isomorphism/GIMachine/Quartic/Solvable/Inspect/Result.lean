module

public import GIMachine.Quartic.Solvable.Inspect.Input
public import GIMachine.Quartic.Solvable.Inspect.Simple
public import GIMachine.Quartic.Solvable.Blocks.Selection

@[expose] public section

/-!
# Uniform RAM inspection of a commuting normal image

The nonreduced branch emits the common-kernel cut. In a reduced
algebra, a unique label transfers control to the field continuation.
Several labels give the block or orbit decision of the full group.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable

open Formula Image GI.FiniteAlgebra GI.FiniteAlgebra.Solvable
open scoped IsMulCommutative

namespace Data

variable {α : Type} {Γ : Context α} {F : α → Frame} (h : Data Γ F)
    (hn : ∀ i, 0 < (F i).N.dimension) (s : ∀ i, List (F i).N.G)
    [∀ i, (listGroup (s i)).Normal] (ha : ∀ i, (F i).N.action.Commuting (listGroup (s i)))

include h

theorem inspectReduced [∀ i, IsMulCommutative ((F i).restrict (s i)).ops]
    (d : Data Γ (fun i => (F i).restrict (s i)))
    (hr : ∀ i, reducedTest ((F i).restrict (s i)).opData) :
    Word Γ (fun i => (F i).inspectBits ((F i).inspect (hn i) (s i) (ha i))) := by
  let U := fun i => (F i).restrict (s i)
  let eq : ∀ i, DecidableEq (U i).ops := fun i => (U i).opData.decEq
  have fin : ∀ i, Finite (U i).ops := fun i => (U i).N.finite_operators
  have red : ∀ i, IsReduced (U i).ops := fun i => (reducedTest_iff (U i).opData).mp (hr i)
  let lab : ∀ i, Fintype (Label (U i).ops) := fun i => labelType (U i).opData
  apply cases_word d.fewLabels
  · apply (Word.bit _ false).congr
    intro i
    exact ((F i.val).inspect_single (hn _) (s _) (ha _) (hr _) i.property).symm
  · let P := fun i => ¬ Fintype.card (Label (U i).ops) ≤ 1
    let e : Subtype P → α := Subtype.val
    have hm := fun i : Subtype P => lt_of_not_ge i.property
    have many : ∀ i : Subtype P, Nontrivial (Label (U (e i)).ops) :=
      fun i => Fintype.one_lt_card_iff_nontrivial.mp (hm i)
    have input := (h.reindex e).blockInput (fun i => s (e i)) (d.reindex e)
    apply ((Word.bit (Γ.reindex e) true).append input.choice).congr
    intro i
    exact ((F i.val).inspect_many (hn _) (s _) (ha _) (hr _) (hm i)).symm

theorem inspect (hs : PermList Γ (fun i => (s i).map (F i).act)) :
    Word Γ (fun i => (F i).inspectBits ((F i).inspect (hn i) (s i) (ha i))) := by
  have d := h.restrict evaluates s hs
  have comm : ∀ i, IsMulCommutative ((F i).restrict (s i)).ops :=
    fun i => (F i).N.algebra_commutes (ha i)
  apply cases_word d.reduced
  · exact (h.reindex Subtype.val).inspectReduced (fun i => hn i.val)
      (fun i => s i.val) (fun i => ha i.val) (d.reindex Subtype.val) (fun i => i.property)
  · have w := (Word.bit Γ true).append ((Num.const Γ 0).put.append d.common)
    apply w.reindex Subtype.val |>.congr
    intro i
    exact ((F i.val).inspect_nil (hn _) (s _) (ha _) i.property).symm

end Data

theorem Inspect.available : Inspect.Available := by
  intro α Γ F h hn s _ ha hs
  exact h.inspect hn s ha hs

end GI.RAM.First.Quartic.Inflation.Solvable
