module

public import Isomorphism.SingleExponential.Auxiliary.Linearization.Assemble
public import Isomorphism.SingleExponential.Auxiliary.Linearization.Move
public import Isomorphism.SingleExponential.Auxiliary.Radical.Labels
public import Isomorphism.SingleExponential.Auxiliary.Radical.Dimension

@[expose] public section

/-!
# The faithful matrix space of a displayed record

The coefficient basis and translation basis form consecutive blocks.
The form kernel and its full matrix algebra are determined by these
blocks and the fixed basis of the first quotient.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.Auxiliary.SingleExponential.Linearization LinearizationRAM
open scoped GI.Auxiliary.SingleExponential.Linearization.Augmented

namespace Equation

variable (k : Equation) (r : k.Ready) (j : ℕ)

abbrev totalBasis := productBasis (k.baseBasis r j).2 (k.layerBasis r j).2

abbrev formBasis := (k.sectionAt r j).augmented.formBasis
  (k.totalBasis r j) (k.baseBasis r j).2 (k.residueBasis r).2

abbrev matrixBasis := (k.sectionAt r j).augmented.matrixBasis
  (k.totalBasis r j) (k.baseBasis r j).2 (k.residueBasis r).2

theorem matrix_limit : (k.matrixBasis r j).1 ≤ k.t^4 := by
  have h := (k.sectionAt r j).augmented.matrixBasis_size
    (k.totalBasis r j) (k.baseBasis r j).2 (k.residueBasis r).2
  refine h.trans ?_
  rw [show k.t^4 = (k.t*k.t)^2 by ring]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul (k.residueBound r) (k.layer_limit r j)) _

end Equation

namespace RecordView

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {k : α → Equation} {r : ∀ i, (k i).Ready} (h : RecordView Γ k r)
include h

variable {j : α → ℕ} (hj : Num Γ j)
include hj

theorem layerView : LayerView (L := fun i => (k i).stage (r i) (j i)) Γ
    (fun i => (k i).sectionAt (r i) (j i))
    (fun i => ((k i).baseBasis (r i) (j i)).2)
    (fun i => ((k i).layerBasis (r i) (j i)).2)
    (fun i => ((k i).residueBasis (r i)).2) := by
  let m := fun i => ((k i).baseBasis (r i) (j i)).1
  have b := (h.base hj).source
  have e := (b.liftFin m).entry Sigma.snd (Num.finIndex Γ m)
  let x := fun z : Σ i, Fin (m i) => ((k z.1).baseBasis (r z.1) (j z.1)).2 z.2
  have a := (h.liftFin m).leftAction (hj.liftFin m) x e
  have z := (h.liftFin m).rightAction (hj.liftFin m) x e
  exact assemble (E := fun i => ((k i).sectionAt (r i) (j i)).actions)
    h.semisimple (h.base hj) (h.cls hj).target a z

theorem augmented : LayerDisplay (L := fun i => (k i).stage (r i) (j i)) Γ
    (fun i => (k i).sectionAt (r i) (j i))
    (fun i => ((k i).baseBasis (r i) (j i)).2)
    (fun i => ((k i).layerBasis (r i) (j i)).2)
    (fun i => ((k i).residueBasis (r i)).2) :=
  LayerView.augmented (h.layerView hj)

end RecordView

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
