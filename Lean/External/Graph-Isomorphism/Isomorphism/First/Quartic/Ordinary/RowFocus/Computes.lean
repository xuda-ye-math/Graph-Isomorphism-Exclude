module

public import Isomorphism.SingleExponential.Ordinary.Timing
public import Isomorphism.First.Enumeration.Table.Computes
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Computes
public import Isomorphism.First.Quartic.Ordinary.RowFocus.Port

@[expose] public section

/-!
# Supplying all local table calls by one table implementation

The physical input, the split columns and the parent header pull back
to every index context. The actual answer function of the invocation
provides validity, including when a question occurs repeatedly.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.RowFocus

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open Layers

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates} {x : α → Port r}

theorem TablesAt.ofComputes {T : ∀ d, 5 ≤ d → Tables.Reduction r d}
    (run : TableRAM.EnumerationComputes T Timing.work) (hd : ∀ i, 5 ≤ (x i).d)
    (ht : ∀ i, (x i).T = T (x i).d (hd i))
    (degree : Num Γ (fun i => (x i).d)) (scale : Num Γ (fun i => Timing.work (x i).d))
    (header : Word Γ (fun i => (x i).header))
    (ok : ∀ i (q : (x i).Task), q.val.Good ((x i).f q)) :
    TablesAt Γ x := by
  intro β Δ e inc G inst s R S t h hs hw
  let y := fun b => (x (e b)).call (R b) (S b) (t b) (h b)
  exact run.split y (fun b => hd (e b)) (fun _ => rfl) (fun b => heq_of_eq (ht (e b)))
    (degree.weaken inc) (scale.weaken inc) hw
    (fun b => (x (e b)).call_valid _ _ _ _ (ok (e b))) (header.weaken inc) S
    (fun _ => rfl) hs

end GI.Quartic.OrdinaryRAM.Regular.RowFocus

