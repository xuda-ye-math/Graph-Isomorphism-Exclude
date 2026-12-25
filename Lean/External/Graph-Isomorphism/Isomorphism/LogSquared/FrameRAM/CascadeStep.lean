module

public import Isomorphism.LogSquared.FrameRAM.CascadeRoot

@[expose] public section

/-! # The local obligation for a replayable descent -/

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

def Correct (r : Root) (a : Node) (s : List Ticket) (w : Bits) : Prop :=
  w ∈ replies a ∧ (∀ t ∈ s, Valid r t) ∧ 1 + debit s ≤ a.v.budget 0

def Return (Γ : Formula.Context α) (r : α → Root) (a : α → Node) (f : α → Policy) : Prop :=
  ∃ (s : α → List Ticket) (w : α → Bits), Stage Γ (fun i => dialogue (f i) (s i)) w ∧
    ∀ i, Correct (r i) (a i) (s i) (w i)

variable {r : α → Root} {a : α → Node} {j : ∀ i, Trail (r i).a (a i)} {p : ∀ i, (a i).Model}

structure Prepared (Γ : Formula.Context α) (r : α → Root) (a : α → Node)
    (j : ∀ i, Trail (r i).a (a i)) (p : ∀ i, (a i).Model) : Prop where
  root : Visible Γ r
  indexed : Trail.Indexed Γ (fun i => (r i).L) j
  localBase : Trail.Base Γ (fun i => (j i).restrictLedger (r i).L (p i))
  ring : Nonunit.Visible Γ (fun i => (a i).scalarBasis)
  fits : ∀ i, Fits (r i) (a i) (j i) (p i)
  pos : ∀ i, 0 < (a i).v.d

theorem Prepared.pull (h : Prepared Γ r a j p) {β : Type} {Δ : Formula.Context β}
    {e : β → α} (inc : Inclusion Γ Δ e) :
    Prepared Δ (r ∘ e) (a ∘ e) (fun i => j (e i)) (fun i => p (e i)) :=
  ⟨h.root.pull inc,h.indexed.pull inc,h.localBase.pull inc,h.ring.weaken inc,
    fun i => h.fits (e i),fun i => h.pos (e i)⟩

def Step : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} {r : α → Root} {a : α → Node}
    {j : ∀ i, Trail (r i).a (a i)} {p : ∀ i, (a i).Model},
    Ends Γ (fun i => (r i).Q) → Prepared Γ r a j p → ∀ f : α → Policy, Return Γ r a f

theorem replayAnswer (b : Node) (h : 0 < b.B.n) {w : Bits}
    (hw : w ∈ replies (Packet.replace b h)) : w ∈ replies b := by
  obtain ⟨z,rfl⟩ := hw
  exact ⟨⟨z.answer,z.2.trans (Packet.preserves b h),z.short⟩,rfl⟩
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
