module

public import GIReduce.LogSquared.Coordinates.LinearIndex

@[expose] public section

/-! # The translation column after deleting a prefix of the natural coordinates -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural
open GI.LogSquared.Coordinates.Native.Readout
open Matrix Module Multiplicative
open scoped MatrixGroups

namespace Descent

variable {F K V : Type} [Field F] [Field K] [AddCommGroup V] [Module K V]
    {n m j t : ℕ}

theorem label_head (n : ℕ) : (labels n (.inl ())).val = 0 := by
  simp [labels,order,Readout.start,finSumFinEquiv]

theorem label_tail (n : ℕ) (x : Ix n) :
    (labels n (.inr x)).val = 1 + (order n x).val := by
  simp [labels,order,finSumFinEquiv,add_comm]

def item (v : Fin t → F) (i : ℕ) := if h : i < t then v ⟨i,h⟩ else 0

def coefficient (v : Fin t → F) (j r s : ℕ) : F :=
  if s = j ∧ j < r then item v (r-(j+1)) else if r = s then 1 else 0

theorem shift (v : Fin t → F) (j r s : ℕ) :
    coefficient v (1+j) (1+r) (1+s) = coefficient v j r s := by
  simp only [coefficient,Nat.add_left_cancel_iff,Nat.add_lt_add_iff_left,add_assoc,
    Nat.add_sub_add_left]

def Column {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι → ℕ)
    (v : Fin t → F) (j : ℕ) (a : SpecialLinearGroup ι F) :=
  ∀ r s, a.val r s = coefficient v j (e r) (e s)

theorem liftColumn (v : Fin t → F) (a : SpecialLinearGroup (Unit ⊕ Ix m) F)
    (h : Column (fun r => (labels m r).val) v j a) :
    Column (fun r => (labels (m+1) r).val) v (1+j) (levi a) := by
  intro r s
  dsimp only
  rcases r with ⟨⟨⟩⟩ | r <;> rcases s with ⟨⟨⟩⟩ | s
  · rw [label_head]
    simp [coefficient,levi,block]
  · rw [label_head,label_tail]
    simp [coefficient,levi,block,Nat.one_add]
  · rw [label_head,label_tail]
    simp [coefficient,levi,block,Nat.one_add]
  · rw [label_tail,label_tail,shift]
    exact h r s

end Descent

end GI.LogSquared.Coordinates.Native
end
