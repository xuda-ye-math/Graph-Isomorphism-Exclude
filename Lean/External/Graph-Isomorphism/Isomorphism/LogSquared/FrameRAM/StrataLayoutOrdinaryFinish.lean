module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryRefine

@[expose] public section

/-! # Charge the last refinement only for the available affine rectangle -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout
open GI.RAM.Auxiliary.SingleExponential
open GI.FiniteAlgebra.Dispatch GI.Position.Batches.Mixed
open GI.FiniteAlgebra Module
namespace Ordinary

variable {α : Type} {Γ : Formula.Context α} {s : α → Session}
    {d : ∀ i, Ordinary (s i)}
variable {u : ∀ i, (d i).d.Flat}
    (r : Read Γ d) (k : Plane.Display Γ (d := fun i => (d i).d) u)
    (h : ∀ i, (d i).Stable (u i))
include r k

include h in
theorem Read.finish (aff : Residual) {m : α → ℕ}
    (edges : Session.Bill Γ s m (fun i => (d i).both (u i))) :
    Session.Bill Γ s (fun i => m i + 2 * (d i).gap (u i)) (fun i => (d i).hit) := by
  refine edges.bind r.src (D := fun i => (d i).hit) (n := fun i => 2 * (d i).gap (u i))
    (fun i => (d i).needs (u i) (h i)) ?_
  intro β Δ e inc c ec hc g
  have v := (r.pull inc).after c hc g
  exact (aff (v := fun i => (s (e i)).tail (c i)) (t := fun i => (d (e i)).after (c i))
    v (b := fun i => u (e i)) (k.pull inc) (fun i x => h (e i) (x : Blocks.Sections.Tail.group (c i)).val)
    (fun i => (d (e i)).aligned (u (e i)) (c i) (h (e i)) (ec i))).change
      (fun i => (d (e i)).adjusted (c i))

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
