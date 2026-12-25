module

public import GIReduce.Bound.LogSquared.Wide.Reserve
public import GIReduce.Bound.LogSquared.Marks.Late

@[expose] public section

/-!
# Late restorations under either incoming frame

All children carry the original path. Duplicating an input changes
neither the parent address nor the order reserve.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
universe i k
variable {d w u a b m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
namespace Track
variable {R : Frame j} {e : ℕ} {v : Internal d}
variable {y : Ticket R e} {H : Frame v}

open GI.Faithful.Linked
variable {g : Internal d} {F : Frame g}
variable (main : GI.CFSG) (he : 0 < e) (entry : y.frame.Entry F)
include main he entry

theorem common_child (x : F.RowSource) (h : x.Contains true)
    (C : (x.presented true).Common) (T : C.presented.Cuts)
    (A B : GeneratorCoset C.group) (hp : T.Cheap F.taskPotential) :
    Child y (T.frame A B) where
  exact := T.frame_exact A B
  compact := T.request_compact A B
  degree := reset_size (Marks.charge_late he entry)
  top := (x.meeting_top C T A B).trans entry.top
  next := Marks.common main he entry x h C T A B hp

theorem joined_child (s : F.Stage true) (z : GeneratorCoset (g.cover.group × g.cover.group))
    (J : s.Joined z) (t : J.Ticket) : Child y t.frame where
  exact := t.exact_frame
  compact := t.compact
  degree := by
    apply reset_size
    cases t <;> exact Marks.charge_late he entry
  top := (s.joined_top z J t).trans entry.top
  next := Marks.joined main he entry s z J t

end Track
end GI.LogSquared.Wide
end
