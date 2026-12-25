module

public import Isomorphism.LogSquared.FrameRAM.Cascade

@[expose] public section

/-! # Erasing the policy, price and witness set from the running program -/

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
structure Slot (V : α → Ticket → Prop) where
  i : α
  ticket : Ticket
  valid : V i ticket
  policy : Policy

variable {V : α → Ticket → Prop}
abbrev Slot.ports (Γ : Formula.Context α) (V : α → Ticket → Prop) :=
  (Γ.reindex (Slot.i (V := V))).adjoin (fun s => s.ticket.arg)

structure Route (Γ : Formula.Context α) (V : α → Ticket → Prop) (M : α → ℕ) where
  asks : Slot V → List Ticket
  result : Slot V → Bits
  safe : ∀ s, Safe (V s.i) (M s.i) s.ticket (asks s) (result s)
  localRun : Stage (Slot.ports Γ V) (fun s => dialogue s.policy (asks s)) result

namespace Route
variable {M : α → ℕ} (p : Route Γ V M)

def rule (i : α) : GI.LogSquared.Feedback.Stack.Rule :=
  fun x l y => ∃ (t : Ticket) (h : V i t) (f : Policy),
    x = t.arg ∧ l = dialogue f (p.asks ⟨i,t,h,f⟩) ∧ y = p.result ⟨i,t,h,f⟩

theorem uniform : GI.LogSquared.Feedback.Stack.Uniform Γ p.rule := by
  intro β Δ g inc x l y h hx
  choose q v f he hl hy using h
  let a := fun i => Slot.mk (g i) (q i) (v i) (f i)
  rw [funext hl,funext hy]
  rw [funext he] at hx
  intro γ e w z b seen hw
  let W := fun i => (q (e i)).arg
  have u : Inclusion (Slot.ports Γ V) ((Δ.reindex e).adjoin W) (a ∘ e) :=
    ⟨Option.map inc.port,by rintro (_ | k) i; exact rfl; exact inc.value k (e i)⟩
  apply (hx.reindex e).letWord
  exact p.localRun u id seen (hw.pull id some (fun _ _ => rfl))
end Route
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
