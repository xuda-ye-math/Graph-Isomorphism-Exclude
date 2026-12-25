module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Reach.Principal
public import Isomorphism.First.Quartic.First.Linear.Jobs.Reach.Homogeneous
public import Isomorphism.First.Quartic.Ordinary.Provenance.Step

@[expose] public section

/-!
# An ordinary parent cannot fabricate an attachment

The row and quotient legs already respect arbitrary predicates on
the auxiliary summand. Only the two elementary windows need the
initial-port calculation. The prepared predicate is automatic on
the linear and orbit inclusions.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration

namespace Regular.Site

open Layers.Visible ElementaryControl

variable (a : Site) (extra : a.L.X.Job → Prop) (first : a.Initial extra)
    (hp : FrameTable.Pointwise a.y.frame)
    (rows : a.RowLifts extra)

include first hp rows

set_option maxHeartbeats 650000 in
private theorem direct_initial (q : a.y.frame.LateJob a.y.exact a.hd a.k)
    (hq : Remaining.direct q ∈ a.path) :
    a.Preserves extra (a.leg (.direct q)) := by
  unfold leg
  erw [Raised.Kit.pick.eq_def]
  cases q with
  | affine y =>
    have H := (Window.direct a).initial_preserves extra first y (.direct y hq)
    simp only [Preserves,Branch.Fragment.price] at H ⊢
    exact H
  | layer u =>
    cases u with
    | upper =>
      have H := a.upper_preserves extra _ a.y.frame.direct_edge (by decide)
        (upper_pointwise hp _ _)
      simp only [Preserves,Raised.Kit.upperPiece,Branch.Fragment.price] at H ⊢
      exact H
    | paired w y =>
      let z := (a.y.frame.lateStage a.y.exact).pack w y
      have H := a.upper_preserves extra _ (a.y.frame.paired_edge z) (by decide)
        (paired_pointwise hp _ _ z)
      simp only [Preserves,Raised.Kit.upperPiece,Branch.Fragment.price] at H ⊢
      exact H
    | rows w =>
      have H := rows.last w
      simp only [Preserves,Branch.Fragment.price,Branch.Fragment.adapt] at H ⊢
      exact H

set_option maxHeartbeats 650000 in
private theorem copy_initial (z : GeneratorCoset a.y.frame.Fiber)
    (q : (a.y.frame.originalFrame z).LateJob (a.y.frame.original_top a.y.exact z) a.hd a.k)
    (hq : Remaining.double z q ∈ a.path) :
    a.Preserves extra (a.leg (.double z q)) := by
  have hd := original_pointwise hp z
  unfold leg
  erw [Raised.Kit.pick.eq_def]
  cases q with
  | affine y =>
    have H := (Window.copied a z).initial_preserves extra first y (.copy z y hq)
    simp only [Preserves,Branch.Fragment.price] at H ⊢
    exact H
  | layer u =>
    cases u with
    | upper =>
      have H := a.upper_preserves extra _ (a.y.frame.copy_direct_edge z) (by decide)
        (upper_pointwise hd _ _)
      simp only [Preserves,Raised.Kit.upperPiece,Branch.Fragment.price] at H ⊢
      exact H
    | paired w y =>
      let s := (a.y.frame.originalFrame z).lateStage (a.y.frame.original_top a.y.exact z)
      have H := a.upper_preserves extra _
        (a.y.frame.copy_paired_edge z (s.pack w y)) (by decide)
        (paired_pointwise hd _ _ (s.pack w y))
      simp only [Preserves,Raised.Kit.upperPiece,Branch.Fragment.price] at H ⊢
      exact H
    | rows w =>
      have H := rows.copy z w
      simp only [Preserves,Branch.Fragment.price,Branch.Fragment.adapt] at H ⊢
      exact H

theorem leg_initial (q : a.Job) (hq : q ∈ a.path) :
    a.Aligned extra (a.visits q) := by
  change a.Preserves extra (a.leg q)
  cases q with
  | direct u => exact a.direct_initial extra first hp rows u hq
  | double z u => exact a.copy_initial extra first hp rows z u hq
  | rows w =>
    have H := rows.first w
    unfold leg
    erw [Raised.Kit.pick.eq_def]
    simp only [Preserves,early,Branch.Fragment.price,Branch.Fragment.adapt] at H ⊢
    exact H

theorem trace_initial : a.Aligned extra (a.P.trace a.node a.f) := by
  rw [← a.trace]
  intro y hy
  obtain ⟨q,hq,hm⟩ := List.mem_flatMap.mp hy
  exact a.leg_initial extra first hp rows q hq y hm

end Regular.Site

namespace Invocation

variable {d e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    (a : Invocation U)

theorem ordinary_meets : a.OrdinaryStep (Prepared.admissibleJob a.R t e hd k) :=
  fun y _ hp => (a.site y).trace_initial _ ⟨fun _ h _ => h,fun _ => True.intro,fun _ => a.correct _⟩ hp
    (a.row_lifts y _)

end Invocation

end GI.Quartic.OrdinaryRAM
