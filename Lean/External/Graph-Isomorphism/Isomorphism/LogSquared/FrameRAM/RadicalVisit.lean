module

public import Isomorphism.LogSquared.FrameRAM.RadicalPass
public import Isomorphism.LogSquared.FrameRAM.PassSelect
public import GIReduce.LogSquared.Positions.BlockLedger

@[expose] public section

/-! # Bind the list of lower panels to the state returned by the same transition -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open Blocks Blocks.Sections FrameTree.Levels
namespace RadicalPass

structure Charge {A k G : Type} [Ring A] [Field k] [Algebra k A] [Group G]
    (M : Layer A k G) (b : ℕ) where
  result : Stack.Reply M.labels
  calls : List Node
  price : squares (calls.map fun v => v.v.d) ≤ (b+4)*M.width^2
  bound : ∀ n ∈ calls.map (fun v => v.v.d), n ≤ M.room

namespace Job
variable (a : Job) (b : ℕ) (j : Fin a.limit) (q : a.State j.val)

structure Visit where
  after : a.State (j.val+1)
  calls : List Node
  frozen : q.answer = none → after.answer = none ∧ calls = []
  price : squares (calls.map fun v => v.v.d) ≤ (b+4)*(gradeDim a.A a.V a.K j.val)^2
  bound : ∀ n ∈ calls.map (fun v => v.v.d), n ≤ finrank a.K a.V

def skip (h : q.answer = none) : a.Visit b j q :=
  ⟨a.miss _ q h,[],fun _ => ⟨rfl,rfl⟩,Nat.zero_le _,fun _ hn => (List.not_mem_nil hn).elim⟩

abbrev ticket (c : GeneratorCoset a.G) (h : q.answer = some c) :=
  a.U.ticket a.x a.y j.isLt q c h

def use (c : GeneratorCoset a.G) (h : q.answer = some c)
    (r : Charge (a.ticket j q c h).input b) : a.Visit b j q where
  after := (a.ticket j q c h).lift r.result
  calls := r.calls
  frozen e := by rw [h] at e; contradiction
  price := by
    have z := r.price
    rw [(a.ticket j q c h).input_width] at z
    exact z
  bound n e := (r.bound n e).trans (a.ticket j q c h).input_room

end Job

end RadicalPass

end GI.LogSquared.FrameRAM
end
