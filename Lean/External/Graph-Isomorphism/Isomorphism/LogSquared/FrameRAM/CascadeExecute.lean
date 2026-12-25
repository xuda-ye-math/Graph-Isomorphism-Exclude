module

public import Isomorphism.LogSquared.FrameRAM.CascadeCalls
public import Isomorphism.LogSquared.FrameRAM.CascadeRule

@[expose] public section

/-! # Realizing the local rule by well-founded stack replay -/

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
namespace Route
variable {V : α → Ticket → Prop} {M : α → ℕ} (p : Route Γ V M)

abbrev Works (i : α) (t : Ticket) (b : {w // w ∈ t.post}) :=
  GI.LogSquared.Feedback.Stack.Executes (p.rule i) (M i) t.arg b.val [] t.fee

def policy (i : α) : Policy := fun t =>
  if h : ∃ b, p.Works i t b then h.choose else ⟨t.possible.choose,t.possible.choose_spec⟩

theorem preference (i : α) (t : Ticket) (h : ∃ b, p.Works i t b) :
    p.Works i t (p.policy i t) := by
  rw [policy,dite_eq_left h]
  exact h.choose_spec

theorem executes (i : α) (t : Ticket) (v : V i t) : p.Works i t (p.policy i t) := by
  induction t using WellFounded.induction (measure Ticket.fee).wf with
  | h t ih =>
    let f := p.policy i
    let s := Slot.mk i t v f
    have good := p.safe s
    apply p.preference
    refine ⟨⟨p.result s,good.2.2.1⟩,?_⟩
    have h : p.rule i t.arg (GI.LogSquared.Feedback.Stack.script ((p.asks s).map (call f))) (p.result s) :=
      ⟨t,v,f,rfl,script f (p.asks s),rfl⟩
    have ok : ∀ e ∈ (p.asks s).map (call f), GI.LogSquared.Feedback.Stack.Ready (p.rule i) (M i) e := by
      intro e he
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
      exact ⟨fun _ => ih u (smaller good hu) (good.2.2.2.1 u hu),fun z => (Bool.noConfusion z)⟩
    have a := GI.LogSquared.Feedback.Stack.execute h good.1 good.2.1 ok rfl
    rw [log,cost] at a
    exact enlarge a good.2.2.2.2

include p in
theorem run (room : Num Γ M) (t : α → Ticket) (v : ∀ i, V i (t i))
    (h : Word Γ (fun i => (t i).arg)) {n : α → ℕ} (fund : Num Γ n)
    (paid : ∀ i, (t i).fee ≤ n i) :
    ∃ y : α → Bits, Word Γ y ∧ ∀ i, y i ∈ (t i).post := by
  let y := fun i => (p.policy i (t i)).val
  have a := GI.LogSquared.Feedback.Stack.replay (y := y) (l := fun _ => []) p.uniform h room fund paid
    (fun i => p.executes i (t i) (v i))
  exact ⟨y,closed a,fun i => (p.policy i (t i)).property⟩
end Route
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
