module

public import Isomorphism.First.Quartic.Ordinary.RowDisplay.Request
public import Isomorphism.First.Quartic.Ordinary.RowPull.Early

@[expose] public section

/-!
# Projecting the early comparison state to the actual ordinary calls
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison.Entry

open GI.RAM GI.RAM.Formula GI.RAM.First
open GI.Quartic.OrdinaryRAM.Regular.Rows (Measured)

variable {α : Type} {Γ : Formula.Context α} {x : α → Entry false}
    (h : Measured Γ (fun i => (x i).x))
    (o : First.Quartic.Inflation.Affine.Height.Operations)
    (z : ∀ i, (x i).EarlyValue) (hz : Word Γ (fun i => (x i).earlyWord (z i)))

include h o hz

theorem firstEarlyProbe :
    Word Γ (fun i => (visibleUpper (x i).x.measure ((x i).firstEarly (z i)).frame).input) :=
  (h.left o).grouped.early_request h.data.measure
    (fun i => (z i).project (x i).earlyFirst)
    (Rows.Paired.coset_project (fun i => (x i).A.E) (fun i => (x i).earlyFirst)
      z (fun i => (x i).A.E.permutation) (earlyColumns h o z hz).1)

theorem secondEarlyProbe :
    Word Γ (fun i => (visibleUpper (x i).x.measure ((x i).secondEarly (z i)).frame).input) :=
  (h.right o).grouped.early_request h.data.measure
    (fun i => (z i).project (x i).earlySecond)
    (Rows.Paired.coset_project (fun i => (x i).B.E) (fun i => (x i).earlySecond)
      z (fun i => (x i).B.E.permutation) (earlyColumns h o z hz).2)

end GI.Quartic.OrdinaryRAM.Regular.Comparison.Entry

