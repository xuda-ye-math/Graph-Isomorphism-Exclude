module

public import Isomorphism.LogSquared.FrameRAM.TrailLineage
public import Isomorphism.LogSquared.FrameRAM.CascadeExecute

@[expose] public section

/-! # Root budgets and the exact answer relation of an erased request -/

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
open GI.LogSquared.Positions
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

structure Root where
  a : Node
  L : Trail.Ledger a
  N : ℕ
  size : L.order.length ≤ N
  Q : Profile → Prop

structure Visible (Γ : Formula.Context α) (r : α → Root) : Prop where
  base : Trail.Base Γ (fun i => (r i).L)
  narrow : ∀ i s w, (r i).Q s → s.Restricts w → (r i).Q w
  drop : ∀ i s w, (r i).Q s → s.Deletes w → (r i).Q w
  scale : Scale Γ (fun i => (r i).a)
  funds : Num Γ (fun i => (r i).N)

theorem Visible.pull {r : α → Root} (v : Visible Γ r) {β : Type} {Δ : Formula.Context β}
    {e : β → α} (inc : Inclusion Γ Δ e) : Visible Δ (r ∘ e) :=
  ⟨v.base.pull inc,fun i => v.narrow (e i),fun i => v.drop (e i),
    v.scale.transport inc (fun _ => rfl),v.funds.weaken inc⟩

def room (r : Root) := r.N^40 + capacity r.a.degree (r.a.degree*r.a.degree)

theorem Visible.room_num {r : α → Root} (v : Visible Γ r) : Num Γ (fun i => room (r i)) :=
  let d := v.base.entry.degree
  (Cap.fixed_power v.funds 40).add (capacity_num d (d.mul d))

abbrev replies (a : Node) : Set Bits := Set.range fun z : Stack.Reply a.solutions => a.output z.answer

theorem possible (a : Node) : (replies a).Nonempty := by
  let _ := Finite.of_injective _ a.faithful
  obtain ⟨z⟩ := mixed_exists a.v.q.task a.left a.right
  exact ⟨_,z,rfl⟩

variable (r : Root) (a : Node) (j : Trail r.a a)

def ticket : Ticket where
  arg := j.wire r.L
  post := replies a
  possible := possible a
  fee := a.v.budget 0

structure Fits (p : a.Model) : Prop where
  aligned : j.Aligned r.L.model p
  bounded : Packet.Fits r.N a
  ok : r.Q a.profile
  history : Trail.Lineage r.a j

def Valid (r : Root) (t : Ticket) : Prop :=
  ∃ (a : Node) (j : Trail r.a a) (p : a.Model), Fits r a j p ∧
    0 < a.v.d ∧ t = ticket r a j

theorem output_le {w : Bits} (hw : w ∈ (ticket r a j).post) : w.length ≤ room r := by
  obtain ⟨z,rfl⟩ := hw
  have h := BoundedPass.space a.act a.faithful z
  exact (h.trans_eq (congrArg (fun n => capacity n (n*n)) j.degree)).trans (Nat.le_add_left _ _)
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
