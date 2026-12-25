module

public import GIMachine.Quartic.Solvable.Inspect.Pieces

@[expose] public section

/-!
# Reading and locating a primitive idempotent

The same bijection performs the two conversions. Forward lookup reads
the row at a given index. Reverse lookup sums indices weighted by the
equality test, which is one exactly at the desired index.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra GI.FiniteAlgebra.Solvable
open scoped IsMulCommutative

namespace Frame

variable (F : Frame) [IsMulCommutative F.ops] [Finite F.ops]
    [DecidableEq F.ops] [IsReduced F.ops] [Fintype (Label F.ops)]

def address : Label F.ops ≃ Fin (Fintype.card (Label F.ops)) :=
  Atom.View.number F.pieces (GI.RAM.Quartic.Inspect.distinct F.opData) (labels_full F.opData)

theorem address_sum (b : Label F.ops) :
    (∑ j, bit ((F.address.symm j).val = b.val) * j.val) = (F.address b).val := by
  rw [Finset.sum_eq_single (F.address b)]
  · rw [Equiv.symm_apply_apply,bit_true rfl,one_mul]
  · intro j _ hj
    have ne : (F.address.symm j).val ≠ b.val := fun he =>
      hj (F.address.symm_apply_eq.mp (Subtype.ext he))
    rw [bit_false ne,zero_mul]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

end Frame

namespace Data

variable {α : Type} {Γ : Context α} {F : α → Frame} (h : Data Γ F)
    [∀ i, IsMulCommutative (F i).ops] [∀ i, Finite (F i).ops]
    [∀ i, DecidableEq (F i).ops] [∀ i, IsReduced (F i).ops] [∀ i, Fintype (Label (F i).ops)]

include h

theorem lookup (j : ∀ i, Fin (Fintype.card (Label (F i).ops)))
    (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => Elimination.row (F i).opData.tests ((F i).address.symm (j i)).val) :=
  h.labelAt (fun i => ⟨(j i).val, by rw [Frame.pieces,GI.RAM.Quartic.Inspect.size]; exact (j i).isLt⟩) hj

theorem locate (b : ∀ i, Label (F i).ops)
    (hb : Word Γ (fun i => Elimination.row (F i).opData.tests (b i).val)) :
    Num Γ (fun i => ((F i).address (b i)).val) := by
  let k := fun i => Fintype.card (Label (F i).ops)
  have j := Num.finIndex Γ k
  have w := (h.liftFin k).lookup Sigma.snd j
  have hit := GI.RAM.Quartic.Inspect.equal (p := fun z : Σ i, Fin (k i) => (F z.1).p)
    (V := fun z => (F z.1).ops) (fun z => (F z.1).opData)
    (fun z => ((F z.1).address.symm z.2).val) (fun z => (b z.1).val) w (hb.liftFin k)
  apply (Num.sumFin h.orderedOperators.cardinal (f := fun i j =>
    bit (((F i).address.symm j).val = (b i).val) * j.val) (hit.mul j)).congr
  exact fun i => (F i).address_sum (b i)

end Data
end GI.RAM.First.Quartic.Inflation.Solvable
