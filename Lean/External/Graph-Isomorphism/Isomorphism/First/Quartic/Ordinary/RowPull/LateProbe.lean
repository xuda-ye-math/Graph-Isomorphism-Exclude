module

public import Isomorphism.First.Quartic.Ordinary.RowPull.Late

@[expose] public section

/-!
# Projecting a late pair to the measured ordinary requests
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison.Supported

open GI.RAM GI.RAM.Formula GI.RAM.First
open GI.Quartic.OrdinaryRAM.Regular.Rows (Measured)

variable {α : Type} {Γ : Formula.Context α} {x : α → Supported}
    (h : Measured Γ (fun i => (x i).x))
    (o : First.Quartic.Inflation.Affine.Height.Operations)
    (z : ∀ i, (x i).LateValue) (hz : Word Γ (fun i => (x i).lateWord (z i)))

include h o hz

theorem firstLateProbe :
    Word Γ (fun i => (visibleUpper (x i).x.measure ((x i).firstLate (z i)).frame).input) :=
  (h.left o).late_request h.data.measure (fun i => (z i).project (x i).lateFirst)
    (Rows.Paired.coset_project (fun i => (x i).A.presented) (fun i => (x i).lateFirst)
      z (fun i => (x i).A.presented.permutation) (lateColumns h o z hz).1)
    (fun i => (x i).joined.first) (leftRelations (x := x) h o)

theorem secondLateProbe :
    Word Γ (fun i => (visibleUpper (x i).x.measure ((x i).secondLate (z i)).frame).input) :=
  (h.right o).late_request h.data.measure (fun i => (z i).project (x i).lateSecond)
    (Rows.Paired.coset_project (fun i => (x i).B.presented) (fun i => (x i).lateSecond)
      z (fun i => (x i).B.presented.permutation) (lateColumns h o z hz).2)
    (fun i => (x i).joined.second) (rightRelations (x := x) h o)

end GI.Quartic.OrdinaryRAM.Regular.Comparison.Supported

