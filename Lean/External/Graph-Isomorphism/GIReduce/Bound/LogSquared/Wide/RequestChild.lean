module

public import GIReduce.Bound.LogSquared.Wide.ZeroReply
public import GIReduce.Bound.LogSquared.Wide.Rows

@[expose] public section

/-!
# Uniform bounds before the zero-mass test

A child may have no active part and still need the full cover.
Control its degree from the parent, without assuming a positive
mass or extending the path by a nonexistent recursive edge.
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

structure Child (y : Ticket R e) (H : Frame v) : Prop where
  exact : H.Exact
  compact : v.Compact
  degree : v.degree+2 ≤ 4*(ordinary y.frame).cost (weight d e)
  top : H.topLog ≤ y.frame.topLog
  next : 0 < H.taskMass → Edge d (weight d e) (ordinary y.frame) (ordinary H)

theorem reset_size (hc : v.degree ≤ y.frame.degree + 2*(weight d e * y.frame.taskMass)) :
    v.degree+2 ≤ 4*(ordinary y.frame).cost (weight d e) := by
  apply le_trans _ (Nat.mul_le_mul_left _ ((ordinary y.frame).weight_le _))
  change v.degree+2 ≤ 4*(y.frame.degree+2+weight d e*y.frame.taskMass)
  omega

theorem upper_child {l : ℕ} (h : y.frame.UpperEdge H l) (hl : l ≤ 4) : Child y H where
  exact := h.exact y.exact
  compact := h.compact
  degree := by
    have hh := (ordinary y.frame).size_le (weight d e)
    change y.job.degree + 2 ≤ _ at hh
    have hv := h.cover.le.trans (Nat.mul_le_mul_right y.job.degree hl)
    omega
  top := h.top.le
  next := Marks.upper h hl

theorem row_child (main : GI.CFSG) (he : ShortClass.degreePower+1 ≤ e)
    (s : y.frame.Stage false) (z : GeneratorCoset (y.job.cover.group × y.job.cover.group))
    (q : Rows.Ticket s z) : Child y q.frame where
  exact := q.exact_frame
  compact := q.compact
  degree := by
    apply reset_size
    have hc := Nat.add_le_add_left (Marks.early_count (F := y.frame) main he) y.frame.degree
    cases q <;> exact hc
  top := q.top.le.trans (s.source z).top_order
  next := Rows.edge s z main he q

def port (h : Child y H) (X : Tariff.Auxiliary.{i}) (hm : 0 < H.taskMass) :
    (family R e X).Port (Sum.inl y) v.Reply v.Good H.taskMass :=
  descend y X H h.exact hm h.compact (h.next hm)

end Track
end GI.LogSquared.Wide
end
