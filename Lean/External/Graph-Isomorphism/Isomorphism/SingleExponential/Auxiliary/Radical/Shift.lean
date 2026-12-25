module

public import Isomorphism.SingleExponential.Auxiliary.Radical.Actions
public import Isomorphism.SingleExponential.Auxiliary.Basis.Linear

@[expose] public section

/-!
# The linear system giving the layer origin

Package the two-sided commutator at each vector as one rectangular
matrix. The same order is used for the right-hand side of the system.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.Residue GI.Auxiliary.Radical

namespace Equation

variable (k : Equation) (r : k.Ready) (j : ℕ)

abbrev shiftBasis := (k.stage r j).equations k.d (k.current r) (k.pairBasis r j).2
abbrev shiftAt := (k.stage r j).shift k.d (k.current r) (k.pairBasis r j).2

theorem shifted [IsSemisimpleRing (k.stage r j).base] :
    (k.stage r j).linear (k.shiftAt r j) = (k.stage r j).delta :=
  (k.stage r j).correct _ _ _

end Equation

namespace RecordView

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {k : α → Equation} {r : ∀ i, (k i).Ready} (h : RecordView Γ k r)
include h

variable {j : α → ℕ} (hj : Num Γ j)
include hj

theorem linear : Map Γ (fun i => ((k i).layerBasis (r i) (j i)).2)
    (fun i => (k i).shiftBasis (r i) (j i))
    (fun i => ((k i).stage (r i) (j i)).linear) := by
  let n := fun i => ((k i).layerBasis (r i) (j i)).1
  have b := (h.cls hj).target
  refine ⟨b,(h.pairs hj).source.linear b,b.collect _ _ ?_⟩
  exact ((h.liftFin n).commutator (hj.liftFin n)
    (fun z => ((k z.1).layerBasis (r z.1) (j z.1)).2 z.2)
    ((b.liftFin n).entry Sigma.snd (Num.finIndex Γ n))).packed

theorem shiftAt : Word Γ (fun i => vector ((k i).layerBasis (r i) (j i)).2
    ((k i).shiftAt (r i) (j i))) := by
  simp only [Equation.shiftAt,Layer.shift]
  exact (h.linear hj).preimage _ (h.delta hj).packed

end RecordView

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
