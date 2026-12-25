module

public import Isomorphism.LogSquared.FrameRAM.CascadeDualLaunch

@[expose] public section

/-! # One observable bit distinguishes the initial and recursive chart readers -/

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
variable {F : α → Page → Prop} {M : α → ℕ} {x : α → Page}

def UniformTag {β : Type} (z : β → Page) :=
  (∀ i, (z i).chart.length = 0) ∨ ∀ i, (z i).chart.length ≠ 0

def Formats (Γ : Formula.Context α) (F : α → Page → Prop) :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ x : β → Page, ∀ h : ∀ i, F (e i) (x i), Word Δ (fun i => (x i).chart) →
      UniformTag x → Visible Δ (fun i => (x i).root) ∧ Boundary Δ (controls (F := F ∘ e) x h)

theorem Formats.split (main : CFSG) (ps : Formats Γ F) (size : ∀ i x, F i x → x.space ≤ M i)
    {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e)
    (t : β → Ticket) (ht : ∀ i, Page.admits (F (e i)) (t i)) (hw : Word Δ (fun i => (t i).arg))
    (f : β → Policy) : Launch Δ (F ∘ e) (M ∘ e) t f := by
  choose z ok hh using ht
  choose s v eq using hh
  obtain ⟨hc,hs⟩ := Fields.split (w := fun i => (z i).chart) (tail := fun i => (s i).arg)
    (hw.congr fun i => congrArg Ticket.arg (eq i))
  rw [funext eq]
  let P := fun i => (z i).chart.length = 0
  have run {γ : Type} (j : γ → β) (a : UniformTag (z ∘ j)) :
      Launch (Δ.reindex j) (F ∘ e ∘ j) (M ∘ e ∘ j)
        (fun i => (z (j i)).shell.stamp (s (j i))) (f ∘ j) := by
    have k : Inclusion Γ (Δ.reindex j) (e ∘ j) := ⟨inc.port,fun t i => inc.value t (j i)⟩
    obtain ⟨u,b⟩ := ps k (z ∘ j) (fun i => ok (j i)) (hc.reindex j) a
    exact launch (x := z ∘ j) main (fun i => size _ _ (ok (j i))) (fun i => ok (j i))
      u b (s ∘ j) (fun i => v (j i)) (hs.reindex j) (f ∘ j)
  unfold Launch
  exact branch (bit_isZero hc.length) (run (@Subtype.val β P) (Or.inl fun i => i.property))
    (run (@Subtype.val β (fun i => ¬P i)) (Or.inr fun i => i.property))
end Dual
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
