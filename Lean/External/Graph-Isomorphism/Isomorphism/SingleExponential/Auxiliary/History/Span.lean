module

public import Isomorphism.SingleExponential.Auxiliary.History.Port

@[expose] public section

/-!
# The two linear restrictions of an endpoint

The history kernel is an image of a preimage in the original
matrix algebra. The projection test uses a preimage through the
opposite action. Both constructions keep the elimination order.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM

namespace Port

variable (q : Port)

abbrev kernel := q.R.kernelRows q.A q.b q.f.coeff.2 q.f.source.2

abbrev history (rs : List q.M) :=
  q.R.historyRows q.A q.b q.f.coeff.2 q.f.source.2 q.c rs

abbrev preimage (rs : List q.M) := q.R.pullRows q.f.cross.2 q.c rs

abbrev pull {C : Subalgebra q.F q.M} (r : Rows C q.t) :=
  q.R.pullBasis q.f.cross.2 q.c q.b r.list r.span

end Port

namespace Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Port} (h : Visible Γ q)
include h

theorem kernel : Word Γ (fun i => (q i).rows (q i).kernel) :=
  h.right.pushRows _ (h.source.coeff.fiber _ h.coeff.coeff.images)

variable {C : ∀ i, Subalgebra (q i).F (q i).M} (r : ∀ i, Rows (C i) (q i).t)
    (hr : Word Γ (fun i => (q i).rows (r i).list))
include hr

theorem history : Word Γ (fun i => (q i).rows ((q i).history (r i).list)) :=
  (Map.identity h.read.source).slice _ hr _ h.kernel

theorem span (l : ∀ i, (q i).f.support.Lifts (C i))
    (hl : Word Γ (fun i => (q i).rows (l i).rows)) :
    Word Γ (fun i => (q i).rows ((q i).f.rows (r i).list (l i))) :=
  BasisRAM.close h.common _ (Elimination.append_rows (h.history r hr) hl)

theorem preimage : Word Γ (fun i => (q i).operators ((q i).preimage (r i).list)) :=
  h.cross.coeff.pushRows _ (h.reverse.fiber _ hr)

theorem pull : Correction Γ (fun i => (q i).b) (fun i => ((q i).pull (r i)).2) :=
  ⟨h.read.target,h.read.target.endBasis.embedded
    (fun i => ((q i).R.pull (C i)).toSubmodule) (fun i => (q i).preimage (r i).list)
    (fun i => (q i).R.pullRows_span _ _ _ (r i).span) (h.preimage r hr)⟩

end Visible

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
