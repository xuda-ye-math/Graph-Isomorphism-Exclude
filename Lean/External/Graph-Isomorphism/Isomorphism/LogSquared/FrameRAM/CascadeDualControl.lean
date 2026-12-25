module

public import Isomorphism.LogSquared.FrameRAM.CascadeDualCharge
public import Isomorphism.LogSquared.FrameRAM.CascadeStep

@[expose] public section

/-! # Reachable boundary services with numbered data and stamped requests -/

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
structure Control where
  root : Root
  x : Rate
  header : Bits
  legal : Ticket → Prop
  inside : ∀ t, Valid root t → legal ((x.stamp header).stamp t)

abbrev Control.shell (c : Control) := c.x.stamp c.header
abbrev roots (g : α → Control) := fun i => (g i).root

def Exact (c : Control) (a : Node) (u : a.Answer) (s : List Ticket) :=
  answers u = a.solutions ∧ (∀ t ∈ s, c.legal t) ∧ debit s ≤ c.x.balance a

def Settled (Γ : Formula.Context α) (g : α → Control) (a : α → Node) (f : α → Policy) :=
  Yield Γ f (Y := fun i => (a i).Answer) (fun i => (a i).output) (fun i => Exact (g i) (a i))

def Good (c : Control) (a : Node) (w : Bits) (s : List Ticket) :=
  w ∈ replies a ∧ (∀ t ∈ s, c.legal t) ∧ 1 + debit s ≤ c.x.price a

def Returned (Γ : Formula.Context α) (g : α → Control) (a : α → Node) (f : α → Policy) :=
  Yield Γ f (Y := fun _ => Bits) (fun _ w => w) (fun i => Good (g i) (a i))

structure Boundary (Γ : Formula.Context α) (g : α → Control) : Prop where
  header : Word Γ (fun i => (g i).header)
  leaf : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ {v : β → Node} {d : ∀ i, Trail (g (e i)).root.a (v i)} {u : ∀ i, (v i).Model},
      Prepared Δ (roots (g ∘ e)) v d u → (∀ i, (v i).v.active ≤ (v i).z.M) → Solved Δ v
  strict : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ {v : β → Node} {d : ∀ i, Trail (g (e i)).root.a (v i)} {u : ∀ i, (v i).Model},
      Prepared Δ (roots (g ∘ e)) v d u → (∀ i, (v i).z.M < (v i).v.active) →
        (∀ i, (v i).StrictInput) → ∀ h : β → Policy, Settled Δ (g ∘ e) v h

open GI.Service Support
variable {g : α → Control} {f : α → Policy}
  {a : α → Node} {j : ∀ i, Trail (g i).root.a (a i)} {p : ∀ i, (a i).Model}

theorem Boundary.pull (b : Boundary Γ g) {β : Type} {Δ : Formula.Context β}
    {e : β → α} (inc : Inclusion Γ Δ e) : Boundary Δ (g ∘ e) := by
  refine ⟨b.header.weaken inc,?_,?_⟩
  · intro γ Ω k kinc
    exact b.leaf (e := e ∘ k) ⟨kinc.port ∘ inc.port,fun t i =>
      (kinc.value (inc.port t) i).trans (inc.value t (k i))⟩
  intro γ Ω k kinc
  exact b.strict (e := e ∘ k) ⟨kinc.port ∘ inc.port,fun t i =>
    (kinc.value (inc.port t) i).trans (inc.value t (k i))⟩
end Dual
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
