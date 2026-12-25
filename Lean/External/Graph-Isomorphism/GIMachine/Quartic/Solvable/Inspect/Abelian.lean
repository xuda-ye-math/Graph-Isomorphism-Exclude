module

public import GIMachine.Quartic.Solvable.Inspect.Common
public import GIMachine.Quartic.Solvable.Inspect.Interface
public import GIMachine.Quartic.Solvable.Inspect.Projections

@[expose] public section

/-!
# The three possible abelian outputs

For nonreduced operators the answer uses the common kernel. With
several primitive labels it uses the image of the first label. The
remaining field case tests the cyclic span of the first pivot.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra
open GI.FiniteAlgebra.Solvable
open scoped IsMulCommutative

namespace Frame

variable (F : Frame) (hn : 0 < F.N.dimension)

abbrev ops := F.N.action.operators

def cyclicBits :=
  let xs := F.N.cyclicRows F.opData (F.N.nonzero hn).val
  if xs.length = F.N.dimension then [false] else true :: F.rows xs

theorem abelian_nil (ha : F.N.Abelian)
    (h : letI := F.N.commutes ha; ¬ reducedTest F.opData) :
    F.simple (F.N.abelianChoice hn ha) =
      (letI := F.N.commutes ha; true :: F.rows (commonRows F.N.coords F.opData)) := by
  let := F.N.commutes ha
  unfold Dispatch.Frame.abelianChoice
  dsimp only
  rw [dite_eq_right h]
  rfl

variable [IsMulCommutative F.ops]

def pieces [Finite F.ops] [IsReduced F.ops] [DecidableEq F.ops] := labels F.opData

theorem abelian_single (ha : F.N.Abelian)
    (h : reducedTest F.opData)
    (hm : letI := F.opData.decEq
          letI := F.N.finite_operators
          letI := (reducedTest_iff F.opData).mp h
          letI := labelType F.opData
          Fintype.card (Label F.ops) ≤ 1) :
    F.simple (F.N.abelianChoice hn ha) = F.cyclicBits hn := by
  unfold Dispatch.Frame.abelianChoice
  dsimp only
  rw [dite_eq_left h,dite_eq_left hm]
  unfold Dispatch.Frame.cyclicChoice cyclicBits
  dsimp only
  split <;> rfl

theorem abelian_many (ha : F.N.Abelian)
    (h : reducedTest F.opData) :
    letI := F.opData.decEq
    letI := F.N.finite_operators
    letI := (reducedTest_iff F.opData).mp h
    letI := labelType F.opData
    ∀ hm : 1 < Fintype.card (Label F.ops),
      F.simple (F.N.abelianChoice hn ha) = true :: F.rows
        (F.N.partRows (F.pieces.head (labels_nonempty _ (labels_full F.opData) hm))) := by
  intro hm
  unfold Dispatch.Frame.abelianChoice
  dsimp only
  rw [dite_eq_left h,dite_eq_right (not_le_of_gt hm)]
  rfl

end Frame

namespace Data

variable {α : Type} {Γ : Context α} {F : α → Frame} (h : Data Γ F)

include h

theorem cyclicBits (hn : ∀ i, 0 < (F i).N.dimension) :
    Word Γ (fun i => (F i).cyclicBits (hn i)) := by
  let v := fun i => ((F i).N.nonzero (hn i)).val
  let xs := fun i => (F i).N.cyclicRows (F i).opData (v i)
  have w := h.cyclic v (h.first hn)
  have k := Elimination.count (p := fun i => (F i).p) (V := fun i => (F i).N.V)
    (cs := fun i => (F i).N.coords.tests) (xs := xs) w
  exact Word.iteEq k h.dimension (Word.bit Γ false) ((Word.bit Γ true).append w)

end Data

end GI.RAM.First.Quartic.Inflation.Solvable
