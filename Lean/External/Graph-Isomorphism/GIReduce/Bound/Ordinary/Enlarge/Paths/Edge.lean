module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Enlarge.Dispatch.UpperPath

@[expose] public section

/-!
# Full cover bounds along ordinary structural edges

An upper edge can make four copies. A projected edge resets
the local domain and may start on a doubled frame. The two
bounds use the original cover and task mass, so they also
apply to any slots retained with trivial projected group.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Height GI.Tasks GI.Bound

variable {d a : ℕ} {j u : Internal d} (F : Frame j) (H : Frame u)

structure OrdinaryEdge (a : ℕ) : Prop where
  exact : F.Exact → H.Exact
  compact : u.Compact
  top : H.topLog ≤ F.topLog
  degree : H.degree ≤ F.degree
  localOrder : H.maxLog ≤ F.maxLog
  positive : 0 < H.taskMass
  step : Label.Step H.taskLabel F.taskLabel
  mass : H.taskMass ≤ 2^18 * F.taskMass
  domain : u.degree ≤ 4*j.degree ∧ H.slotWidth ≤ F.slotWidth ∨
    u.degree ≤ F.degree + 2*((Scales.mk d).P ^ sparseExponent a 0 * F.taskMass)

variable {F H}

theorem UpperEdge.ordinary {copies : ℕ} (h : F.UpperEdge H copies)
    (a : ℕ) (hc : copies ≤ 4) (hp : 0 < H.taskMass) : F.OrdinaryEdge H a where
  exact := h.exact
  compact := h.compact
  top := h.top.le
  degree := h.retainedTop.le
  localOrder := h.localOrder
  positive := hp
  step := h.step hp
  mass := h.mass.trans (Nat.mul_le_mul_right _ (hc.trans (by decide)))
  domain := Or.inl ⟨h.cover.le.trans (Nat.mul_le_mul_right _ hc),h.width⟩

theorem OrdinaryEdge.rank (h : F.OrdinaryEdge H a) :
    H.taskLabel.rank < F.taskLabel.rank :=
  Label.next_rank (x := F.taskLabel) (by intro he; cases he) (.first h.step)

end GI.Faithful.Ordinary.Frame

namespace GI.Faithful.Ordinary.Frame.Stage

open GI.Simple GI.Bound GI.Height GI.Faithful.Linked

variable {d a : ℕ} {j : Internal d} {F : Frame j} {b : Bool} (s : F.Stage b)
    (w : GeneratorCoset (j.cover.group × j.cover.group)) (ord : ExceptionalOrder.{0} d a)

variable (hd : 5 ≤ d) (q : s.Child w hd) (models : GI.CFSG.Factors)

include ord models in
theorem ordinary_of_step (h : Tasks.Label.Step q.val.frame.taskLabel F.taskLabel) :
    F.OrdinaryEdge q.val.frame a where
  exact _ := q.val.exact_frame
  compact := q.val.compact
  top := (s.child_controls w q.val).1
  degree := (s.retains_top w q.val).le
  localOrder := (s.child_controls w q.val).2
  positive := s.child_positive w hd q
  step := h
  mass := ((s.source w).ticket_classified models b (s.contains w) q.val).trans
    (Nat.mul_le_mul (by decide) (F.active_mass b))
  domain := Or.inr ((s.reset_bound w ord q.val).trans
    (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) _))

include ord models in
theorem early_edge {v : F.Stage false} (y : v.Child w hd) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor) :
    F.OrdinaryEdge y.val.frame a :=
  v.ordinary_of_step w ord hd y models
    (child_step w y.val models estimates (v.child_positive w hd y))

end GI.Faithful.Ordinary.Frame.Stage
