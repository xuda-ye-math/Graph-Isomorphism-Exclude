module

public import Isomorphism.LogSquared.FrameRAM.StrataArchiveRead

@[expose] public section

/-! # Reconstructing a valid root with the canonical projective lifts -/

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
namespace Archive
variable {α : Type} {Γ : Formula.Context α} {b : α → Archive}

namespace Decoded
variable (h : Decoded Γ b)
include h

theorem entry : Entry Γ (fun i => (b i).node) (fun i => (b i).ledger.order) := by
  have w := Numbered.portTests (fun i => (b i).node)
    (d := fun i => (b i).layout.front) h.order
  exact ⟨h.task.data h.prime h.order.degree (fun i => Packet.fits_native _ (b i).pos),
    w.weights (fun i => (b i).logOrder),h.cutoff,h.cap⟩

theorem scalar : Nonunit.Visible Γ (fun i => (b i).node.scalarBasis) :=
  h.task.ring h.prime

set_option maxHeartbeats 600000 in
theorem base : Trail.Base Γ (r := fun i => (b i).node) (fun i => (b i).ledger) := by
  let s := fun i => (b i).node
  let d := fun i => (b i).layout.front
  have a : RegularOrder.Read Γ d := h.order
  let c : Numbered.ink s d := fun i => ⟨(b i).letters.vec,(b i).letters.dual⟩
  have t : Numbered.Tables s Γ d c :=
    Numbered.tablesFromMarks (p := s) (d := d) (c := c) h.marks
  exact ⟨h.entry,Numbered.pointTests s a,(Numbered.portTests s a).cuts,
    Stacked.ready (fun i => (b i).layout) h.keys.read a,Numbered.readBook s a t⟩

theorem visible : Visible Γ (fun i => (b i).root) :=
  ⟨h.base,fun _ _ _ _ _ => trivial,fun _ _ _ _ _ => trivial,
    Or.inl ⟨threshold,fun i => (b i).cutoff⟩,h.funds⟩
end Decoded
end Archive

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
