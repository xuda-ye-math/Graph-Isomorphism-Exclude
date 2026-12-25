module

public import Isomorphism.SingleExponential.Auxiliary.Radical.Affine

@[expose] public section

/-!
# The clean radical layer at a displayed label

The input consists of the two original action rows at the label.
They determine the motion, its image unit in the first quotient,
its linear action on the layer and its affine translation term.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.Residue GI.Auxiliary.Radical

namespace RecordView

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {k : α → Equation} {r : ∀ i, (k i).Ready} (h : RecordView Γ k r)
include h

variable {j : α → ℕ} (hj : Num Γ j) (good : ∀ i, (k i).claim (r i) (j i+1))
include hj

variable (a : ∀ i, (k i).G × (k i).H)
    (ha : Word Γ (fun i => vector (k i).left.op ((k i).A.action (a i).1).val))
    (hb : Word Γ (fun i => vector (k i).right.op ((k i).B.action (a i).2).val))
include ha hb

theorem act : Map Γ (fun i => ((k i).layerBasis (r i) (j i)).2)
    (fun i => ((k i).layerBasis (r i) (j i)).2)
    (fun i => ((k i).stage (r i) (j i)).act ((k i).motion (r i) (j i) (good i) (a i))) :=
  h.motionMap hj (fun i => (k i).motion (r i) (j i) (good i) (a i))
    (h.matched hj good a ha hb).1 (h.matched hj good a ha hb).2

theorem image : Word Γ (fun i => vector ((k i).residueBasis (r i)).2
    (((k i).stage (r i) (j i)).image ((k i).motion (r i) (j i) (good i) (a i))).val) :=
  h.motionImage (j := j) (fun i => (k i).motion (r i) (j i) (good i) (a i))
    (h.matched hj good a ha hb).1

theorem shift : Word Γ (fun i => vector ((k i).layerBasis (r i) (j i)).2
    (((k i).matched (r i) (j i) (good i)).shift ((k i).shiftAt (r i) (j i)) (a i))) := by
  simp only [Layer.Lifts.shift]
  exact h.motionShift hj (fun i => (k i).motion (r i) (j i) (good i) (a i))
    (h.matched hj good a ha hb).1 (h.matched hj good a ha hb).2

end RecordView

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
