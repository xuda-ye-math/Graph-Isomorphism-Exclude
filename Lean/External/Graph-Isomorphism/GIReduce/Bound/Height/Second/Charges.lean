module

public import GIReduce.Bound.Height.Second.Counts

@[expose] public section

/-!
# Ordinary mass allowances for one complete structural step

Each upper job contributes its actual task mass. A row job is charged
the active inner mass of the relevant frame. Even a separate
restoration on each side with coefficient 20480 fits the ordinary
generation bound.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Inflated

variable {d k b : ℕ} {j : Internal d} {F : Frame j} {ht : F.Exact} {hd : 5 ≤ d}

def LateJob.upperMass : F.LateJob ht hd k → ℕ
  | .layer .upper => F.direct.taskMass
  | .layer (.paired w y) => (F.paired ((F.lateStage ht).pack w y)).taskMass
  | _ => 0

def LateJob.rowMass : F.LateJob ht hd k → ℕ
  | .layer (.rows _) => F.activeMass true
  | _ => 0

def Remaining.upperMass : F.Remaining ht hd k → ℕ
  | .direct q => q.upperMass
  | .rows _ => 0
  | .double _ q => q.upperMass

def Remaining.rowMass : F.Remaining ht hd k → ℕ
  | .direct q => q.rowMass
  | .rows _ => F.activeMass false
  | .double _ q => q.rowMass

def Remaining.allowance (q : F.Remaining ht hd k) :=
  q.upperMass + 2*(20480*q.rowMass)

variable (F ht hd) (A : AffineSolver d k) (ha : A.Priced b) (fee : ℕ)

theorem late_upperMass (f : F.LateAnswers ht hd k) :
    (((F.late ht hd A ha fee).requests f).map LateJob.upperMass).sum ≤ 3*F.taskMass := by
  apply (F.late_sum ht hd A ha fee f LateJob.upperMass
    (u := F.taskMass) (r := 0) (v := 2*F.taskMass)
    (F.upper_taskMass _ F.bundled_witness) (fun _ => le_rfl)
    (fun w y => F.double_taskMass ((F.lateStage ht).pack w y) _ F.bundled_witness)
    (fun _ => rfl)).trans
  omega

theorem late_rowMass (f : F.LateAnswers ht hd k) :
    (((F.late ht hd A ha fee).requests f).map LateJob.rowMass).sum ≤ F.activeMass true := by
  apply (F.late_sum ht hd A ha fee f LateJob.rowMass
    (u := 0) (r := F.activeMass true) (v := 0)
    le_rfl (fun _ => le_rfl) (fun _ _ => le_rfl) (fun _ => rfl)).trans
  omega

variable (f : F.Services ht hd k)

theorem layers_upperMass :
    (((F.layers ht hd A ha fee).requests f).map Remaining.upperMass).sum ≤ 9*F.taskMass := by
  apply (F.layers_sum ht hd A ha fee f Remaining.upperMass
    (u := 3*F.taskMass) (r := 0) (v := 6*F.taskMass)
    (F.late_upperMass ht hd A ha fee _) (fun _ => le_rfl) ?_).trans (by omega)
  intro z
  apply ((F.originalFrame z).late_upperMass (F.original_top ht z) hd A ha fee _).trans
  have := F.original_mass_le z
  omega

theorem layers_rowMass :
    (((F.layers ht hd A ha fee).requests f).map Remaining.rowMass).sum ≤ 3*F.taskMass := by
  apply (F.layers_sum ht hd A ha fee f Remaining.rowMass
    (u := F.activeMass true) (r := F.activeMass false) (v := 2*F.taskMass)
    (F.late_rowMass ht hd A ha fee _) (fun _ => le_rfl) ?_).trans (by
      have := F.both_mass
      omega)
  intro z
  exact ((F.originalFrame z).late_rowMass (F.original_top ht z) hd A ha fee _).trans
    (((F.originalFrame z).active_mass true).trans (F.original_mass_le z))

theorem allowance_sum (l : List (F.Remaining ht hd k)) :
    (l.map Remaining.allowance).sum =
      (l.map Remaining.upperMass).sum + 2*(20480*(l.map Remaining.rowMass).sum) := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons,List.sum_cons,ih,Remaining.allowance]
    omega

theorem layers_allowance :
    (((F.layers ht hd A ha fee).requests f).map Remaining.allowance).sum ≤
      2^18 * F.taskMass := by
  rw [F.allowance_sum]
  have := F.layers_upperMass ht hd A ha fee f
  have := F.layers_rowMass ht hd A ha fee f
  omega

end GI.Faithful.Ordinary.Frame
