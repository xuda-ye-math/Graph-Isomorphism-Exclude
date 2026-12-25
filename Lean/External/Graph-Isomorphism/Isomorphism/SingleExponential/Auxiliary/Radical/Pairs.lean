module

public import Isomorphism.SingleExponential.Auxiliary.Radical.Level
public import Isomorphism.SingleExponential.Auxiliary.Basis.Blocks

@[expose] public section

/-!
# The matched ring and its image in the first quotient

Take the preimage of the displayed radical power under subtraction
of the two coefficient inclusions. The image of these ordered pairs
in the residue algebra is computed through the first projection.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.Residue GI.Auxiliary.Radical

open GI.Auxiliary.Residue.Diagonal (productBasis)

namespace RecordView

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {k : α → Equation} {r : ∀ i, (k i).Ready} (h : RecordView Γ k r)
include h

variable {j : α → ℕ} (hj : Num Γ j)
include hj

theorem pairRows : Word Γ (fun i => matrix
    (productBasis ((k i).current (r i)) ((k i).current (r i)))
    (((k i).stage (r i) (j i)).pairRows (k i).d ((k i).current (r i))
      ((k i).firstBasis (r i)) ((k i).secondBasis (r i)))) := by
  have a := h.first.product h.second
  obtain ⟨f,g⟩ := h.map.source.projections h.map.source
  have e := a.thenMap (f.sub g)
  exact a.pushRows _ (e.fiber _ (h.power hj))

theorem pairs : Map Γ (fun i => ((k i).pairBasis (r i) (j i)).2)
    (fun i => productBasis ((k i).current (r i)) ((k i).current (r i)))
    (fun i => ((k i).stage (r i) (j i)).matched.val.toLinearMap) :=
  (h.map.source.product h.map.source).embedded
    (fun i => ((k i).stage (r i) (j i)).matched.toSubmodule) _
    (fun i => ((k i).stage (r i) (j i)).pair_span (k i).d ((k i).current (r i))
      ((k i).firstBasis (r i)) ((k i).secondBasis (r i))) (h.pairRows hj)

theorem pairRing : Nonunit.Visible Γ (fun i => ((k i).pairBasis (r i) (j i)).2) :=
  restricted (productRing h.current h.current)
    (fun i => ((k i).stage (r i) (j i)).matched.val)
    (fun _ => Subtype.val_injective) (h.pairs hj)

theorem pairFirst : Map Γ (fun i => ((k i).pairBasis (r i) (j i)).2)
    (fun i => (k i).current (r i))
    (fun i => (LinearMap.fst (k i).F (↥(r i).1) (↥(r i).1)).comp
      ((k i).stage (r i) (j i)).matched.val.toLinearMap) :=
  (h.pairs hj).thenMap (h.map.source.projections h.map.source).1

theorem projection : Map Γ (fun i => ((k i).pairBasis (r i) (j i)).2)
    (fun i => ((k i).residueBasis (r i)).2)
    (fun i => ((k i).stage (r i) (j i)).proj.toLinearMap) :=
  (h.pairFirst hj).thenMap h.residue

theorem base : Map Γ (fun i => ((k i).baseBasis (r i) (j i)).2)
    (fun i => ((k i).residueBasis (r i)).2)
    (fun i => ((k i).stage (r i) (j i)).base.val.toLinearMap) :=
  h.residue.target.embedded (fun i => ((k i).stage (r i) (j i)).base.toSubmodule) _
    (fun i => ((k i).stage (r i) (j i)).base_span ((k i).pairBasis (r i) (j i)).2)
    (h.projection hj).images

theorem baseRing : Nonunit.Visible Γ (fun i => ((k i).baseBasis (r i) (j i)).2) :=
  restricted h.semisimple (fun i => ((k i).stage (r i) (j i)).base.val)
    (fun _ => Subtype.val_injective) (h.base hj)

end RecordView

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
