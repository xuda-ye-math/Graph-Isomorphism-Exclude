module

public import Isomorphism.First.Quartic.Ordinary.RowDisplay.Measured
public import Isomorphism.First.Quartic.Ordinary.RowDisplay.Labels
public import Isomorphism.First.Quartic.Ordinary.RowPull.Answer
public import Isomorphism.First.Quartic.Ordinary.RowPull.Projection
public import Isomorphism.First.Quartic.Ordinary.RowProgram.Finish

@[expose] public section

/-!
# The two restoration pullbacks at the early stage

First recover the visible projections from the original paired state.
The fixed-side relations are computed using the canonical grouping,
not the original owners. The supplied answer may be arbitrary.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison.Entry

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Linked GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Rows (Measured)
open GI.Faithful.Linked.Presented.Side

variable (r : Entry false)

abbrev EarlyValue := GeneratorCoset (r.A.Pairs r.B)
abbrev earlyNumbered := r.A.pairNumbered r.B
abbrev earlyFirst := r.A.left r.B
abbrev earlySecond := r.A.right r.B

def earlyWord (z : r.EarlyValue) := Pullback.coset r.earlyNumbered.action z

abbrev firstEarly (z : r.EarlyValue) : r.A.Ticket r.B := .first z
abbrev secondEarly (z : r.EarlyValue) : r.A.Ticket r.B := .second z

variable {α : Type} {Γ : Formula.Context α} {x : α → Entry false}
    (h : Measured Γ (fun i => (x i).x))
    (o : First.Quartic.Inflation.Affine.Height.Operations)
    (z : ∀ i, (x i).EarlyValue) (hz : Word Γ (fun i => (x i).earlyWord (z i)))

include h o hz

theorem earlyColumns :
    Word Γ (fun i => Pullback.coset
      ((x i).A.E.permutation.comp (x i).earlyFirst) (z i)) ∧
    Word Γ (fun i => Pullback.coset
      ((x i).B.E.permutation.comp (x i).earlySecond) (z i)) :=
  Rows.Paired.split (fun i => (x i).A.E.permutation.comp (x i).earlyFirst)
    (fun i => (x i).B.E.permutation.comp (x i).earlySecond)
    z (h.top.degree.add (h.count o)) hz

theorem firstEarlyPull (y : ∀ i, ((x i).firstEarly (z i)).Reply)
    (hy : Word Γ (fun i => ((x i).firstEarly (z i)).job.encodeReply (y i))) :
    Word Γ (fun i => (x i).earlyState (((x i).firstEarly (z i)).restore (y i))) := by
  have p := (h.left o).grouped
  have n := p.topDegree.add p.marks
  exact Rows.Paired.early_answer (fun i => (x i).A.E) (fun i => (x i).earlyNumbered)
    (fun i => (x i).earlyFirst) z (n.add n) n hz (earlyColumns h o z hz).1
    p.old p.relations y hy

theorem secondEarlyPull (y : ∀ i, ((x i).secondEarly (z i)).Reply)
    (hy : Word Γ (fun i => ((x i).secondEarly (z i)).job.encodeReply (y i))) :
    Word Γ (fun i => (x i).earlyState (((x i).secondEarly (z i)).restore (y i))) := by
  have p := (h.right o).grouped
  have n := p.topDegree.add p.marks
  exact Rows.Paired.early_answer (fun i => (x i).B.E) (fun i => (x i).earlyNumbered)
    (fun i => (x i).earlySecond) z (n.add n) n hz (earlyColumns h o z hz).2
    p.old p.relations y hy

end GI.Quartic.OrdinaryRAM.Regular.Comparison.Entry

