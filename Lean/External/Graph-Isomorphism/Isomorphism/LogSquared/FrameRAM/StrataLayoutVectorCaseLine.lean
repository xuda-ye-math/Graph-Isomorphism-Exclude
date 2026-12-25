module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutVectorCase

@[expose] public section

/-! # Prime dimension pays for the line even in the two zero branches -/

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
open GI.LogSquared.Coordinates GI.RAM.ShortRead
open GI.RAM.First.Quartic.Inflation.Affine.Correction
namespace VectorCase
variable {α : Type} {Γ : Formula.Context α} {s : α → Session} {v : ∀ i, VectorCase (s i)}
variable (h : Read Γ v)
include h

theorem Read.pull {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Read Δ (s := s ∘ e) (fun i => v (e i)) :=
  ⟨h.data.pull inc,h.left.weaken inc,h.right.weaken inc⟩

theorem Read.line (a : ∀ i, (v i).request.Scalar) :
    Session.Bill Γ s (fun i => (v i).d.n) (fun i => (v i).lines) := by
  apply Session.Bill.change (A := fun i => (v i).request.hit) _ (fun i => (v i).correct)
  apply h.data.check
  intro β Δ e inc live
  exact ((h.data.pull inc).scalar live (fun i => a (e i))).widen (fun i => (v (e i)).bound)
end VectorCase
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
