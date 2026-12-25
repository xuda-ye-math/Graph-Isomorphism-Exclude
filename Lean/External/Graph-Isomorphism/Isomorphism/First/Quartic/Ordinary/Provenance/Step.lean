module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Provenance.Rows
public import Isomorphism.First.Quartic.Ordinary.Provenance.Active

@[expose] public section

/-!
# Ordinary visits preserve the frame invariant

Every visit occurs in one of the actual legs of the two-stage
dialogue. Upper quotients keep the lifts. Doubling first pairs both
lifts on the occupied slots. The row and equation cases use their
separate port analyses.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration

namespace Regular.Site

open Layers.Visible ElementaryControl

variable (a : Site) (hp : FrameTable.Pointwise a.y.frame)
    (rows : a.RowLifts (fun _ => True))

include hp rows

set_option maxHeartbeats 650000 in
private theorem direct_step (q : a.y.frame.LateJob a.y.exact a.hd a.k)
    (hq : Remaining.direct q ∈ a.path) :
    a.Preserves (fun _ => True) (a.leg (.direct q)) := by
  unfold leg
  erw [Raised.Kit.pick.eq_def]
  cases q with
  | affine y =>
    have H := (Window.direct a).preserves y (.direct y hq)
    simp only [Preserves,Branch.Fragment.price] at H ⊢
    exact H
  | layer u =>
    cases u with
    | upper =>
      have H := a.upper_preserves (fun _ => True) _ a.y.frame.direct_edge (by decide)
        (upper_pointwise hp _ _)
      simp only [Preserves,Raised.Kit.upperPiece,Branch.Fragment.price] at H ⊢
      exact H
    | paired w y =>
      let z := (a.y.frame.lateStage a.y.exact).pack w y
      have H := a.upper_preserves (fun _ => True) _ (a.y.frame.paired_edge z) (by decide)
        (paired_pointwise hp _ _ z)
      simp only [Preserves,Raised.Kit.upperPiece,Branch.Fragment.price] at H ⊢
      exact H
    | rows w =>
      have H := rows.last w
      simp only [Preserves,Branch.Fragment.price,Branch.Fragment.adapt] at H ⊢
      exact H

set_option maxHeartbeats 650000 in
private theorem copy_step (z : GeneratorCoset a.y.frame.Fiber)
    (q : (a.y.frame.originalFrame z).LateJob (a.y.frame.original_top a.y.exact z) a.hd a.k)
    (hq : Remaining.double z q ∈ a.path) :
    a.Preserves (fun _ => True) (a.leg (.double z q)) := by
  have hd := original_pointwise hp z
  unfold leg
  erw [Raised.Kit.pick.eq_def]
  cases q with
  | affine y =>
    have H := (Window.copied a z).preserves y (.copy z y hq)
    simp only [Preserves,Branch.Fragment.price] at H ⊢
    exact H
  | layer u =>
    cases u with
    | upper =>
      have H := a.upper_preserves (fun _ => True) _ (a.y.frame.copy_direct_edge z) (by decide)
        (upper_pointwise hd _ _)
      simp only [Preserves,Raised.Kit.upperPiece,Branch.Fragment.price] at H ⊢
      exact H
    | paired w y =>
      let s := (a.y.frame.originalFrame z).lateStage (a.y.frame.original_top a.y.exact z)
      have H := a.upper_preserves (fun _ => True) _
        (a.y.frame.copy_paired_edge z (s.pack w y)) (by decide)
        (paired_pointwise hd _ _ (s.pack w y))
      simp only [Preserves,Raised.Kit.upperPiece,Branch.Fragment.price] at H ⊢
      exact H
    | rows w =>
      have H := rows.copy z w
      simp only [Preserves,Branch.Fragment.price,Branch.Fragment.adapt] at H ⊢
      exact H

theorem leg_step (q : a.Job) (hq : q ∈ a.path) :
    a.Aligned (fun _ => True) (a.visits q) := by
  change a.Preserves (fun _ => True) (a.leg q)
  cases q with
  | direct u => exact a.direct_step hp rows u hq
  | double z u => exact a.copy_step hp rows z u hq
  | rows w =>
    have H := rows.first w
    unfold leg
    erw [Raised.Kit.pick.eq_def]
    simp only [Preserves,early,Branch.Fragment.price,Branch.Fragment.adapt] at H ⊢
    exact H

theorem trace_step : a.Aligned (fun _ => True) (a.P.trace a.node a.f) := by
  rw [← a.trace]
  intro y hy
  obtain ⟨q,hq,hm⟩ := List.mem_flatMap.mp hy
  exact a.leg_step hp rows q hq y hm

end Regular.Site

namespace Invocation

variable {d e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    (a : Invocation U)

theorem ordinary_step : a.OrdinaryStep (fun _ => True) :=
  fun y _ hp => (a.site y).trace_step hp (a.row_lifts y (fun _ => True))

theorem visited_pointwise (aux : a.AuxiliaryStep (fun _ => True))
    {y : Mixed.Ticket a.R e} (hy : a.visited y) : FrameTable.Pointwise y.frame :=
  a.pointwise_of_steps (fun _ => True) a.ordinary_step aux hy

end Invocation
end GI.Quartic.OrdinaryRAM
