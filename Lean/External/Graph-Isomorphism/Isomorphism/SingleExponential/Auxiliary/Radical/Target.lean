module

public import Isomorphism.SingleExponential.Auxiliary.Radical.Adjusted

@[expose] public section

/-!
# The adjusted target in the current algebra

Apply the ordered identity witnesses to the original target. The
second witness multiplies on the left and the inverse of the first
multiplies on the right.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.Residue GI.Auxiliary.Radical

namespace Equation

variable (k : Equation) (r : k.Ready) (j : ℕ) (good : k.claim r (j+1))

theorem adjusted_value :
    (k.adjusted r j good).u.val = ((k.originAt r j good).right.val * (k.targetUnit r).val) *
      ((k.originAt r j good).left⁻¹).val := by
  simp only [adjusted,originAt,current,firstBasis,secondBasis,Level.target_val]

end Equation

namespace RecordView

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {k : α → Equation} {r : ∀ i, (k i).Ready} (h : RecordView Γ k r)
include h

variable {j : α → ℕ} (hj : Num Γ j) (good : ∀ i, (k i).claim (r i) (j i+1))
include hj

theorem adjustedProduct : Word Γ (fun i => vector ((k i).current (r i))
    ((((k i).originAt (r i) (j i) (good i)).right.val * ((k i).targetUnit (r i)).val) *
      (((k i).originAt (r i) (j i) (good i)).left⁻¹).val)) := by
  have inv := BasisRAM.inverse h.current
    (fun i => ((k i).originAt (r i) (j i) (good i)).left) (h.origins hj good).1
  exact h.current.mul _ _ (h.current.mul _ _ (h.origins hj good).2 h.target) inv

theorem adjusted : Word Γ (fun i => vector ((k i).current (r i))
    ((k i).adjusted (r i) (j i) (good i)).u.val) := by
  simp only [Equation.adjusted_value]
  exact h.adjustedProduct hj good

end RecordView

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
