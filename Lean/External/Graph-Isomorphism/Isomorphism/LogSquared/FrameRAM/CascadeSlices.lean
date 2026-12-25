module

public import Isomorphism.LogSquared.FrameRAM.CascadeStack
public import Isomorphism.LogSquared.FrameRAM.CascadeAfter

@[expose] public section

/-! # Recover a full coset from the packed child replies -/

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
open GI.Service Sheet
open GI.RAM.Auxiliary.SingleExponential.Double
variable {r : α → Root} {b : α → Sheet} {p : ∀ i, (b i).node.Model}
variable {x : ∀ i, (b i).Mark} {a : ∀ i, Sheet.Anchor (x i) (p i)}

set_option maxHeartbeats 520000 in
theorem slices (f : α → Policy) (h : Bridge Γ r b p) (v : Anchor.Given a Γ)
    (ctx : Anchor.ContextReady Γ x p) :
    ∃ (l : α → List Ticket) (y : ∀ i, Stack.Reply (Bands.Record.labels (M := (a i).layer))),
      Stage Γ (fun i => dialogue (f i) (l i))
        (fun i => Solvable.reply (a i).host.act (y i).answer) ∧
        ∀ i, Bill (r i) (b i) (l i) (stacked a i) := by
  obtain ⟨l,z,w,g⟩ := send (a := a) f h v
  let n := Anchor.count a
  let W := fun i => (Anchor.children a i).output (z i).answer
  let Δ := Γ.adjoin (batch n W)
  have j : Inclusion Γ Δ id := ⟨some,fun _ _ => rfl⟩
  have t : Anchor.Given a Δ :=
    ⟨v.toScanData.pull j,v.kernel.weaken j,v.transversal.weaken j⟩
  have s : Solved (Δ.bindFin n) (Anchor.children a) := by
    refine ⟨fun i => (z i).answer,?_,fun i => (z i).sound⟩
    exact series_entries (n := n) (f := fun i t => W ⟨i,t⟩) (Word.input Δ none)
  obtain ⟨y,k⟩ := Anchor.solve (p := p) a (ctx.pull j) t (fun _ => s)
  exact ⟨l,y,after w k,g⟩
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
