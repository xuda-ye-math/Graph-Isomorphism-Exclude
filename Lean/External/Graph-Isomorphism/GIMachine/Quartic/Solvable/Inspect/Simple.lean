module

public import GIMachine.Quartic.Solvable.Inspect.Pieces

@[expose] public section

/-!
# Uniform computation of the abelian frame choice
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable

open Formula Image GI.FiniteAlgebra GI.FiniteAlgebra.Solvable
open scoped IsMulCommutative

namespace Data

variable {α : Type} {Γ : Context α} {F : α → Frame} (h : Data Γ F)

include h

theorem abelianReduced [∀ i, IsMulCommutative (F i).ops]
    (hn : ∀ i, 0 < (F i).N.dimension) (ha : ∀ i, (F i).N.Abelian)
    (hr : ∀ i, reducedTest (F i).opData) :
    Word Γ (fun i => (F i).simple ((F i).N.abelianChoice (hn i) (ha i))) := by
  let eq : ∀ i, DecidableEq (F i).ops := fun i => (F i).opData.decEq
  have fin : ∀ i, Finite (F i).ops := fun i => (F i).N.finite_operators
  have red : ∀ i, IsReduced (F i).ops := fun i => (reducedTest_iff (F i).opData).mp (hr i)
  let lab : ∀ i, Fintype (Label (F i).ops) := fun i => labelType (F i).opData
  apply cases_word h.fewLabels
  · apply (h.cyclicBits hn).reindex Subtype.val |>.congr
    intro i
    exact ((F i.val).abelian_single (hn _) (ha _) (hr _) i.property).symm
  · let P := fun i => ¬ Fintype.card (Label (F i).ops) ≤ 1
    let e : Subtype P → α := Subtype.val
    have hm := fun i : Subtype P => lt_of_not_ge i.property
    apply ((Word.bit (Γ.reindex e) true).append ((h.reindex e).firstPart hm)).congr
    intro i
    exact ((F i.val).abelian_many (hn _) (ha _) (hr _) (hm i)).symm

theorem abelianChoice (hn : ∀ i, 0 < (F i).N.dimension) (ha : ∀ i, (F i).N.Abelian) :
    Word Γ (fun i => (F i).simple ((F i).N.abelianChoice (hn i) (ha i))) := by
  have comm : ∀ i, IsMulCommutative (F i).ops := fun i => (F i).N.commutes (ha i)
  apply cases_word h.reduced
  · exact (h.reindex Subtype.val).abelianReduced (fun i => hn i.val)
      (fun i => ha i.val) (fun i => i.property)
  · apply ((Word.bit Γ true).append h.common).reindex Subtype.val |>.congr
    intro i
    exact ((F i.val).abelian_nil (hn _) (ha _) i.property).symm

end Data

theorem Inspect.abelian : Inspect.Abelian := by
  intro α Γ F h hn ha
  exact h.abelianChoice hn ha

end GI.RAM.First.Quartic.Inflation.Solvable
