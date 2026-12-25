module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutInitial

@[expose] public section

/-! # The two chart readers give one program for every reachable request -/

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

namespace Scope
variable {α : Type} {Γ : Formula.Context α}

variable {s : α → Scope} {x : α → Page}

def Descent : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {g : β → Control} {N : β → ℕ},
    Num Δ N → (∀ i, Supply (g i) (N i)) → Change Δ g

theorem formats (main : CFSG) (cv : CoverFacts) (pol : PolarFacts) (step : Descent)
    (hb : Num Γ (fun i => (s i).B)) (first : ∀ i, (x i).chart = [])
    (sound : ∀ i, (s i).Sound (x i))
    (init : ∀ h : ∀ i, family s x i (x i),
      ∃ d, Exhibit Γ (controls (F := family s x) x h) d) :
    Formats Γ (family s x) := by
  intro β Δ e inc y hy hw tag
  have hx : ∀ i, family s x i (x i) := fun _ => Or.inl rfl
  obtain ⟨d,a⟩ := init hx
  have t := a.funds
  change Allowance Γ (fun i => (x i).rate.r) (fun i => (x i).rate.W) at t
  rw [funext (fun i => (sound i).sameR),funext (fun i => (sound i).sameW)] at t
  have init' : ∀ h : ∀ i, family (s ∘ e) (x ∘ e) i ((x ∘ e) i),
      ∃ d, Exhibit Δ (controls (F := family (s ∘ e) (x ∘ e)) (x ∘ e) h) d :=
    fun _ => ⟨_,a.pull inc⟩
  obtain ⟨_,g⟩ := identify (s := s ∘ e) (x := x ∘ e)
    (fun i => first (e i)) (fun i => sound (e i)) (t.pull inc) init' y hy hw tag
  refine ⟨g.root,g.boundary main cv pol (step (N := fun i => (s (e i)).box (y i)) ?_ ?_)⟩
  · exact box_num (s := s ∘ e) (x := y) (hb.weaken inc) g.root.funds
  exact fun i => supply (valid (sound (e i)) (hy i)) (hy i)

end Scope
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
