module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryAligned
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryTranslateRead
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupBind

@[expose] public section

/-! # Two successive comparisons recover the transporter for both boundaries -/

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

theorem Read.edges {m n : α → ℕ}
    (first : Session.Bill Γ s m (fun i => ((d i).above (u i) (h i)).hit))
    (second : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ c : ∀ i, GeneratorCoset (s (e i)).G,
        Read Δ (s := fun i => (s (e i)).tail (c i))
          (fun i => ((d (e i)).below (u (e i)) (h (e i))).after (c i)) →
        Session.Bill Δ (fun i => (s (e i)).tail (c i)) (n ∘ e)
          (fun i => (((d (e i)).below (u (e i)) (h (e i))).after (c i)).hit)) :
    Session.Bill Γ s (fun i => m i + n i) (fun i => (d i).both (u i)) := by
  have t := first.change (fun i => (d i).high (u i) (h i))
  refine t.bind r.src (D := fun i => (d i).both (u i)) (n := n) (fun _ _ a => a.2) ?_
  intro β Δ e inc c ec hc g
  exact (second inc c (((r.below k h).pull inc).after c hc g)).change
    (fun i => (d (e i)).second (u (e i)) (c i) (h (e i)) (ec i))

def Residual : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {v : β → Session} {t : ∀ i, Ordinary (v i)}
    {b : ∀ i, (t i).d.Flat}, Read Δ t → Plane.Display Δ (d := fun i => (t i).d) b →
    (∀ i, (t i).Stable (b i)) → (∀ i, (t i).Fixed (b i)) →
    Session.Bill Δ v (fun i => 2 * (t i).gap (b i)) (fun i => (t i).hit)

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
