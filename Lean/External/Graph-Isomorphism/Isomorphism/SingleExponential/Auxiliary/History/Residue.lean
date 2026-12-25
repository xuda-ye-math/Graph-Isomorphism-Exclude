module

public import Isomorphism.SingleExponential.Auxiliary.History.Record
public import Isomorphism.SingleExponential.Auxiliary.Basis.Residual

@[expose] public section

/-!
# Semisimple quotient of a displayed balanced history

Compute radical rows in the current basis. The displayed quotient
map uses the same ordered representatives as the residue comparisons.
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

theorem radical : Word Γ (fun i => matrix ((k i).current (r i))
    (Computed.radicalRows ((k i).current (r i)) (k i).d)) :=
  BasisRAM.Residue.radical h.current

theorem residue : Map Γ (fun i => (k i).current (r i))
    (fun i => (Computed.semisimple ((k i).current (r i)) (k i).d).2)
    (fun i => (bar (M := ↥(r i).1) (k i).F).toLinearMap) :=
  BasisRAM.Residue.map h.current

theorem semisimple : Nonunit.Visible Γ
    (fun i => (Computed.semisimple ((k i).current (r i)) (k i).d).2) :=
  BasisRAM.Residue.algebra h.current

end RecordView

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
