module

public import Isomorphism.LogSquared.FrameRAM.CascadeDualPage

@[expose] public section

/-! # A uniform local program from the framed input alone -/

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

theorem Pages.pull (ps : Pages Γ F) {β : Type} {Δ : Formula.Context β}
    {e : β → α} (inc : Inclusion Γ Δ e) : Pages Δ (F ∘ e) := by
  intro γ Ω k kinc
  exact ps (e := e ∘ k) ⟨kinc.port ∘ inc.port,fun t i =>
    (kinc.value (inc.port t) i).trans (inc.value t (k i))⟩

set_option maxHeartbeats 600000 in
theorem execute (main : CFSG) (ps : Pages Γ F) (size : ∀ i x, F i x → x.space ≤ M i)
    (t : α → Ticket) (ht : ∀ i, Page.admits (F i) (t i)) (hw : Word Γ (fun i => (t i).arg))
    (f : α → Policy) :
    ∃ (l : α → List Ticket) (y : α → Bits),
      (∀ i, Safe (Page.admits (F i)) (M i) (t i) (l i) (y i)) ∧
      Stage Γ (fun i => dialogue (f i) (l i)) y := by
  choose x ok hh using ht
  choose s v e using hh
  obtain ⟨hc,hs⟩ := Fields.split (w := fun i => (x i).chart) (tail := fun i => (s i).arg)
    (hw.congr fun i => congrArg Ticket.arg (e i))
  obtain ⟨u,b⟩ := ps (e := id) (Δ := Γ) ⟨id,fun _ _ => rfl⟩ x ok hc
  have valid := v
  choose a j p h pos eq using v
  let z := fun i => Packet.fits_native (a i) (pos i)
  have d := prepare (j := j) (p := p) u h z pos
    (hs.congr fun i => congrArg Ticket.arg (eq i))
  obtain ⟨l,y,w,good⟩ := step main b d f
  refine ⟨l,y,?_,w⟩
  intro i
  rw [e i]
  have bound := size i (x i) (ok i)
  have c := replayAnswer (a i) (z i) (good i).1
  have hr : y i ∈ (s i).post := by rw [eq i]; exact c
  refine ⟨((x i).size (valid i)).trans bound,((x i).output (valid i) hr).trans bound,hr,(good i).2.1,?_⟩
  rw [eq i]
  exact (good i).2.2
end Dual
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
