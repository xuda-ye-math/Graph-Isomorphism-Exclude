module

public import GIReduce.Bound.Height.Second.Sums

@[expose] public section

/-!
# Counting the actual structural children

A complete visit has at most four final upper jobs and three
projected row jobs. The ordinary task that produced this visit is
not itself counted as a child.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Inflated GI.Faithful.Ordinary.Elementary

variable {d k b : ℕ} {j : Internal d} {F : Frame j} {ht : F.Exact} {hd : 5 ≤ d}

def LateJob.upperCount : F.LateJob ht hd k → ℕ
  | .layer q => q.upperCount
  | .affine _ => 0

def LateJob.rowCount : F.LateJob ht hd k → ℕ
  | .layer q => q.rowCount
  | .affine _ => 0

def Remaining.upperCount : F.Remaining ht hd k → ℕ
  | .direct q => q.upperCount
  | .rows _ => 0
  | .double _ q => q.upperCount

def Remaining.rowCount : F.Remaining ht hd k → ℕ
  | .direct q => q.rowCount
  | .rows _ => 1
  | .double _ q => q.rowCount

variable (F ht hd) (A : AffineSolver d k) (ha : A.Priced b) (fee : ℕ)

theorem late_upperCount (f : F.LateAnswers ht hd k) :
    (((F.late ht hd A ha fee).requests f).map LateJob.upperCount).sum ≤ 2 :=
  F.late_sum ht hd A ha fee f _ (u := 1) (r := 0) (v := 1)
    le_rfl (fun _ => le_rfl) (fun _ _ => le_rfl) (fun _ => rfl)

theorem late_rowCount (f : F.LateAnswers ht hd k) :
    (((F.late ht hd A ha fee).requests f).map LateJob.rowCount).sum ≤ 1 :=
  F.late_sum ht hd A ha fee f _ (u := 0) (r := 1) (v := 0)
    le_rfl (fun _ => le_rfl) (fun _ _ => le_rfl) (fun _ => rfl)

variable (f : F.Services ht hd k)

theorem layers_upperCount :
    (((F.layers ht hd A ha fee).requests f).map Remaining.upperCount).sum ≤ 4 :=
  F.layers_sum ht hd A ha fee f _ (u := 2) (r := 0) (v := 2)
    (F.late_upperCount ht hd A ha fee _) (fun _ => le_rfl)
    (fun z => (F.originalFrame z).late_upperCount (F.original_top ht z) hd A ha fee _)

theorem layers_rowCount :
    (((F.layers ht hd A ha fee).requests f).map Remaining.rowCount).sum ≤ 3 :=
  F.layers_sum ht hd A ha fee f _ (u := 1) (r := 1) (v := 1)
    (F.late_rowCount ht hd A ha fee _) (fun _ => le_rfl)
    (fun z => (F.originalFrame z).late_rowCount (F.original_top ht z) hd A ha fee _)

end GI.Faithful.Ordinary.Frame
