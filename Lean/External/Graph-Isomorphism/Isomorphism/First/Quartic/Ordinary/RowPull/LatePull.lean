module

public import Isomorphism.First.Quartic.Ordinary.RowPull.Late

@[expose] public section

/-!
# Pulling late replies back to the unprojected pair

The two formulas use the same routine on the selected side. Both
receive the original paired coset, so a projection does not discard
correlations needed by the next restoration.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison.Supported

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Quartic.OrdinaryRAM.Regular.Rows (Measured)

variable {α : Type} {Γ : Formula.Context α} {x : α → Supported}
    (h : Measured Γ (fun i => (x i).x))
    (o : First.Quartic.Inflation.Affine.Height.Operations)
    (z : ∀ i, (x i).LateValue) (hz : Word Γ (fun i => (x i).lateWord (z i)))

include h o hz

theorem firstLatePull (y : ∀ i, ((x i).firstLate (z i)).Reply)
    (hy : Word Γ (fun i => ((x i).firstLate (z i)).job.encodeReply (y i))) :
    Word Γ (fun i => (x i).lateState (((x i).firstLate (z i)).restore (y i))) := by
  have p := h.left o
  have n := p.topDegree.add p.marks
  exact Rows.Paired.late_answer (fun i => (x i).A.presented) (fun i => (x i).lateNumbered)
    (fun i => (x i).lateFirst) z (n.add n) n hz (lateColumns h o z hz).1
    p.old (fun i => (x i).joined.first) (leftRelations (x := x) h o) y hy

theorem secondLatePull (y : ∀ i, ((x i).secondLate (z i)).Reply)
    (hy : Word Γ (fun i => ((x i).secondLate (z i)).job.encodeReply (y i))) :
    Word Γ (fun i => (x i).lateState (((x i).secondLate (z i)).restore (y i))) := by
  have p := h.right o
  have n := p.topDegree.add p.marks
  exact Rows.Paired.late_answer (fun i => (x i).B.presented) (fun i => (x i).lateNumbered)
    (fun i => (x i).lateSecond) z (n.add n) n hz (lateColumns h o z hz).2
    p.old (fun i => (x i).joined.second) (rightRelations (x := x) h o) y hy

end GI.Quartic.OrdinaryRAM.Regular.Comparison.Supported

