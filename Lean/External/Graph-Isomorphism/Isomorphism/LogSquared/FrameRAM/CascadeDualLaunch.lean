module

public import Isomorphism.LogSquared.FrameRAM.CascadeDualDriver
public import Isomorphism.LogSquared.FrameRAM.CascadeDualManual

@[expose] public section

/-! # An entire call once the tag identifies its chart format -/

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

abbrev Launch (Γ : Formula.Context α) (F : α → Page → Prop) (M : α → ℕ)
    (t : α → Ticket) (f : α → Policy) :=
  Yield Γ f (Y := fun _ => Bits) (fun _ y => y)
    (fun i y l => Safe (Page.admits (F i)) (M i) (t i) l y)

theorem launch (main : CFSG) (size : ∀ i, (x i).space ≤ M i) (ok : ∀ i, F i (x i))
    (u : Visible Γ (fun i => (x i).root))
    (b : Boundary Γ (controls (F := F) x ok)) (s : α → Ticket)
    (valid : ∀ i, Valid (x i).root (s i)) (hs : Word Γ (fun i => (s i).arg))
    (f : α → Policy) :
    Launch Γ F M (fun i => (x i).shell.stamp (s i)) f := by
  have v := valid
  choose a j p h pos eq using v
  let z := fun i => Packet.fits_native (a i) (pos i)
  have d := prepare (j := j) (p := p) u h z pos
    (hs.congr fun i => congrArg Ticket.arg (eq i))
  obtain ⟨l,y,w,good⟩ := step main b d f
  refine ⟨l,y,w,?_⟩
  intro i
  have c := replayAnswer (a i) (z i) (good i).1
  have hr : y i ∈ (s i).post := by rw [eq i]; exact c
  refine ⟨((x i).size (valid i)).trans (size i),((x i).output (valid i) hr).trans (size i),
    hr,(good i).2.1,?_⟩
  change 1 + debit (l i) ≤ ((x i).shell.stamp (s i)).fee
  rw [eq i]
  exact (good i).2.2
end Dual
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
