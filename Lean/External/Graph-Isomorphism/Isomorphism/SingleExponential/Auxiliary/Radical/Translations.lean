module

public import Isomorphism.SingleExponential.Auxiliary.Radical.Pairs
public import Isomorphism.SingleExponential.Auxiliary.Basis.Factor
public import Isomorphism.SingleExponential.Auxiliary.Basis.FactorSpace

@[expose] public section

/-!
# Translation rows and the layer basis

The translation subspace combines the next radical power with
differences from the matched ring whose residue vanishes. Both lists
are computed by taking linear preimages in the displayed bases.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.Residue GI.Auxiliary.Radical

namespace Equation

variable (k : Equation) (r : k.Ready) (j : ℕ)

abbrev sectionAt := (k.stage r j).lookup k.d (k.current r) (k.pairBasis r j).2
abbrev thinRows := (k.stage r j).thinRows k.d (k.current r) (k.pairBasis r j).2
abbrev lowerRows := (k.stage r j).lowerRows k.d (k.current r)
abbrev translations := (k.stage r j).translations k.d (k.current r) (k.pairBasis r j).2
abbrev spans := (k.stage r j).translations_span k.d (k.current r) (k.pairBasis r j).2
abbrev liftLayer := Space.sectionOf (k.upperBasis r j).2 (k.translations r j) (k.spans r j)

end Equation

namespace RecordView

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {k : α → Equation} {r : ∀ i, (k i).Ready} (h : RecordView Γ k r)
include h

variable {j : α → ℕ} (hj : Num Γ j)
include hj

theorem readBase : Map Γ (fun i => ((k i).pairBasis (r i) (j i)).2)
    (fun i => ((k i).baseBasis (r i) (j i)).2)
    (fun i => ((k i).stage (r i) (j i)).read.toLinearMap) :=
  (h.projection hj).factor (h.base hj) (fun _ => Subtype.val_injective) _
    (fun _ _ => rfl)

theorem lookup (x : ∀ i, ((k i).stage (r i) (j i)).base)
    (hx : Word Γ (fun i => vector ((k i).baseBasis (r i) (j i)).2 (x i))) :
    Word Γ (fun i => vector ((k i).pairBasis (r i) (j i)).2
      (((k i).sectionAt (r i) (j i)).lift (x i))) := by
  simp only [Equation.sectionAt,Layer.lookup]
  exact (h.readBase hj).preimage x hx

theorem diff : Map Γ (fun i => ((k i).pairBasis (r i) (j i)).2)
    (fun i => ((k i).upperBasis (r i) (j i)).2)
    (fun i => ((k i).stage (r i) (j i)).diff) := by
  obtain ⟨a,b⟩ := h.map.source.projections h.map.source
  exact ((h.pairs hj).thenMap (a.sub b)).factor (h.upper hj)
    (fun _ => Subtype.val_injective) _ (fun _ _ => rfl)

theorem thinRows : Word Γ (fun i => matrix ((k i).pairBasis (r i) (j i)).2
    ((k i).thinRows (r i) (j i))) :=
  (h.pairFirst hj).fiber _ h.radical

theorem lowerRows : Word Γ (fun i => matrix ((k i).upperBasis (r i) (j i)).2
    ((k i).lowerRows (r i) (j i))) :=
  (h.upper hj).fiber _ (h.power (hj.add (Num.const _ 1)))

theorem translations : Word Γ (fun i => matrix ((k i).upperBasis (r i) (j i)).2
    ((k i).translations (r i) (j i))) :=
  Elimination.append_rows (h.lowerRows hj) ((h.diff hj).pushRows _ (h.thinRows hj))

theorem liftLayer : Map Γ (fun i => ((k i).layerBasis (r i) (j i)).2)
    (fun i => ((k i).upperBasis (r i) (j i)).2)
    (fun i => (k i).liftLayer (r i) (j i)) :=
  FactorSpace.embedding (h.upper hj).source _
    (fun i => (k i).spans (r i) (j i)) (h.translations hj)

theorem cls : Map Γ (fun i => ((k i).upperBasis (r i) (j i)).2)
    (fun i => ((k i).layerBasis (r i) (j i)).2)
    (fun i => ((k i).stage (r i) (j i)).cls) :=
  FactorSpace.projection (h.upper hj).source _
    (fun i => (k i).spans (r i) (j i)) (h.translations hj)

theorem delta : Map Γ (fun i => ((k i).pairBasis (r i) (j i)).2)
    (fun i => ((k i).layerBasis (r i) (j i)).2)
    (fun i => ((k i).stage (r i) (j i)).delta) :=
  (h.diff hj).thenMap (h.cls hj)

end RecordView

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
