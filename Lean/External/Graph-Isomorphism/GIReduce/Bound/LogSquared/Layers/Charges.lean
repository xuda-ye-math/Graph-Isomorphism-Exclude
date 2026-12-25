module

public import GIReduce.Bound.LogSquared.Layers.Sums

@[expose] public section

/-!
# Ordinary mass allowances for one complete structural step

Each upper job contributes its actual task mass. A row job is charged
the active inner mass of the relevant frame. Even a separate
restoration on each side with coefficient 20480 fits the ordinary
generation bound.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Faithful.Ordinary.Frame

open GI.LogSquared.Affine

open GI.Faithful.Inflated

variable {d : ℕ} {j : Internal d} {F : Frame j} {ht : F.Exact} {hd : 5 ≤ d}

def RawLateJob.upperMass : F.RawLateJob ht hd → ℕ
  | .layer .upper => F.direct.taskMass
  | .layer (.paired w y) => (F.paired ((F.lateStage ht).pack w y)).taskMass
  | _ => 0

def RawLateJob.rowMass : F.RawLateJob ht hd → ℕ
  | .layer (.rows _) => F.activeMass true
  | _ => 0

def RawRemaining.upperMass : F.RawRemaining ht hd → ℕ
  | .direct q => q.upperMass
  | .rows _ => 0
  | .double _ q => q.upperMass

def RawRemaining.rowMass : F.RawRemaining ht hd → ℕ
  | .direct q => q.rowMass
  | .rows _ => F.activeMass false
  | .double _ q => q.rowMass

def RawRemaining.allowance (q : F.RawRemaining ht hd) :=
  q.upperMass + 2*(20480*q.rowMass)

variable (F ht hd) (fee : ℕ)

theorem rawLate_upperMass (f : F.RawLateAnswers ht hd) :
    (((F.rawLate ht hd fee).requests f).map RawLateJob.upperMass).sum ≤ 3*F.taskMass := by
  apply (F.rawLate_sum ht hd fee f RawLateJob.upperMass
    (u := F.taskMass) (r := 0) (v := 2*F.taskMass)
    (F.upper_taskMass _ F.bundled_witness) (fun _ => le_rfl)
    (fun w y => F.double_taskMass ((F.lateStage ht).pack w y) _ F.bundled_witness)
    (fun _ => rfl)).trans
  omega

theorem rawLate_rowMass (f : F.RawLateAnswers ht hd) :
    (((F.rawLate ht hd fee).requests f).map RawLateJob.rowMass).sum ≤ F.activeMass true := by
  apply (F.rawLate_sum ht hd fee f RawLateJob.rowMass
    (u := 0) (r := F.activeMass true) (v := 0)
    le_rfl (fun _ => le_rfl) (fun _ _ => le_rfl) (fun _ => rfl)).trans
  omega

variable (f : F.RawServices ht hd)

theorem rawLayers_upperMass :
    (((F.rawLayers ht hd fee).requests f).map RawRemaining.upperMass).sum ≤ 9*F.taskMass := by
  apply (F.rawLayers_sum ht hd fee f RawRemaining.upperMass
    (u := 3*F.taskMass) (r := 0) (v := 6*F.taskMass)
    (F.rawLate_upperMass ht hd fee _) (fun _ => le_rfl) ?_).trans (by omega)
  intro z
  apply ((F.originalFrame z).rawLate_upperMass (F.original_top ht z) hd fee _).trans
  have := F.original_mass_le z
  omega

theorem rawLayers_rowMass :
    (((F.rawLayers ht hd fee).requests f).map RawRemaining.rowMass).sum ≤ 3*F.taskMass := by
  apply (F.rawLayers_sum ht hd fee f RawRemaining.rowMass
    (u := F.activeMass true) (r := F.activeMass false) (v := 2*F.taskMass)
    (F.rawLate_rowMass ht hd fee _) (fun _ => le_rfl) ?_).trans (by
      have := F.both_mass
      omega)
  intro z
  exact ((F.originalFrame z).rawLate_rowMass (F.original_top ht z) hd fee _).trans
    (((F.originalFrame z).active_mass true).trans (F.original_mass_le z))

theorem rawAllowance_sum (l : List (F.RawRemaining ht hd)) :
    (l.map RawRemaining.allowance).sum =
      (l.map RawRemaining.upperMass).sum + 2*(20480*(l.map RawRemaining.rowMass).sum) := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons,List.sum_cons,ih,RawRemaining.allowance]
    omega

theorem rawLayers_allowance :
    (((F.rawLayers ht hd fee).requests f).map RawRemaining.allowance).sum ≤
      2^18 * F.taskMass := by
  rw [F.rawAllowance_sum]
  have := F.rawLayers_upperMass ht hd fee f
  have := F.rawLayers_rowMass ht hd fee f
  omega

end GI.Faithful.Ordinary.Frame
end
