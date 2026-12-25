module

public import Isomorphism.LogSquared.FrameRAM.CascadeDualTerminal

@[expose] public section

/-! # Reducing the uniform page driver to the strict transition -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

open DualAxis FrameTree FrameTree.Levels
namespace Dual
open GI.Service

def Manual (Γ : Formula.Context α) (F : α → Page → Prop) :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ x : β → Page, ∀ h : ∀ i, F (e i) (x i), Word Δ (fun i => (x i).chart) →
      (∃ t, Exhibit Δ (controls (F := F ∘ e) x h) t) ∧
        Change Δ (controls (F := F ∘ e) x h)

theorem Manual.pages (main : CFSG) (cv : CoverFacts) (pol : PolarFacts)
    {F : α → Page → Prop} (z : Manual Γ F) : Pages Γ F := by
  intro β Δ e inc x h w
  obtain ⟨⟨t,b⟩,c⟩ := z inc x h w
  exact ⟨b.root,b.boundary main cv pol c⟩
end Dual
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
