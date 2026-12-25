module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Regular.Visible.Arms

@[expose] public section

/-!
# Exhaustive dispatch of an ordinary node

The two upper forms of the direct and duplicate dialogues all reduce
to the same stopping test. For the remaining five cases the data and
the physical ports are exactly those of the corresponding arm.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

namespace Site

variable (a : Site) (m : ℕ) (c : Controller) (N : ℕ)

set_option maxHeartbeats 1800000 in
private theorem visible_direct_part (h : a.VisibleCases m c N)
    (q : a.y.frame.LateJob a.y.exact a.hd a.k) (hq : Remaining.direct q ∈ a.path) :
    a.VisiblePart m c N (.direct q) := by
  cases q with
  | affine y => exact h.active.direct y hq
  | layer u =>
    cases u with
    | upper =>
      exact h.upper.run (Exit.Target.upperTarget a _ a.y.frame.direct_edge (by decide))
    | paired w y =>
      exact h.upper.run (Exit.Target.upperTarget a _
        (a.y.frame.paired_edge ((a.y.frame.lateStage a.y.exact).pack w y)) (by decide))
    | rows w => exact h.rows.last w hq

set_option maxHeartbeats 1800000 in
private theorem visible_copy_part (h : a.VisibleCases m c N) (z : GeneratorCoset a.y.frame.Fiber)
    (q : (a.y.frame.originalFrame z).LateJob (a.y.frame.original_top a.y.exact z) a.hd a.k)
    (hq : Remaining.double z q ∈ a.path) : a.VisiblePart m c N (.double z q) := by
  cases q with
  | affine y => exact h.active.copy z y hq
  | layer u =>
    cases u with
    | upper =>
      exact h.upper.run (Exit.Target.upperTarget a _ (a.y.frame.copy_direct_edge z) (by decide))
    | paired w y =>
      let s := (a.y.frame.originalFrame z).lateStage (a.y.frame.original_top a.y.exact z)
      exact h.upper.run (Exit.Target.upperTarget a _
        (a.y.frame.copy_paired_edge z (s.pack w y)) (by decide))
    | rows w => exact h.rows.copy z w hq

set_option maxHeartbeats 1800000 in
theorem visible_part (h : a.VisibleCases m c N) :
    ∀ q ∈ a.path, a.VisiblePart m c N q := by
  intro q hq
  cases q with
  | direct q => exact a.visible_direct_part m c N h q hq
  | double z q => exact a.visible_copy_part m c N h z q hq
  | rows w =>
    have H := h.rows.first w hq
    unfold VisiblePart leg
    erw [Raised.Kit.pick.eq_def]
    simp only [VisiblePerforms,early,Branch.Fragment.price,Branch.Fragment.adapt,arm,
      Format.visibleWord,visibleFormat] at H ⊢
    exact H

theorem visible_ordinary (hN : 1 ≤ N) (h : a.VisibleCases m c N) :
    a.visible.Local a.P a.f a.node m a.d c.combined.code (regularVisible a.R a.y) (c.combined.fee N) :=
  a.visible_run m c N hN h.layers (a.visible_part m c N h)

end Site

end GI.Quartic.OrdinaryRAM.Regular

