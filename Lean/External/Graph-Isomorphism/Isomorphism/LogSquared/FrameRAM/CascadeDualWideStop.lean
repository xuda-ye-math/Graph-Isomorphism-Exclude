module

public import Isomorphism.LogSquared.FrameRAM.CascadeDualTerminal
public import Isomorphism.LogSquared.FrameRAM.LocalWideLeaf

@[expose] public section

/-! # Small total active weight gives a charged answer without changing level -/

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
open GI.Service Support
variable {g : α → Control} {f : α → Policy}
  {a : α → Node} {j : ∀ i, Trail (g i).root.a (a i)} {p : ∀ i, (a i).Model}

variable {d : stock g a} (h : Retained Γ g a j p d)
include h

theorem Retained.low : Num Γ (fun i => bit ((a i).v.active ≤ 130*(g i).x.W)) := by
  have v := h.localBase.entry.toWeights.amount
  apply (v.iteLe ((Num.const Γ 130).mul h.funds.width) (Num.const Γ 1) (Num.const Γ 0)).congr
  intro i
  split
  · exact (bit_true ‹_›).symm
  · exact (bit_false ‹_›).symm

theorem Retained.stop (main : CFSG) (cv : CoverFacts) (pol : PolarFacts)
    (small : ∀ i, (a i).v.active ≤ 130*(g i).x.W) (f : α → Policy) :
    Settled Γ g a f := by
  obtain ⟨y,w,e⟩ := Local.Loaded.wideLeaf main cv pol h.access h.funds h.toPrepared.equipped small
  exact ⟨fun _ => [],y,done w,fun i => ⟨e i,by simp,Nat.zero_le _⟩⟩
end Dual
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
