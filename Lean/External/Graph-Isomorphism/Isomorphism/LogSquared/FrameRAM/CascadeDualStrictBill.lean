module

public import Isomorphism.LogSquared.FrameRAM.CascadeDualDouble
public import Isomorphism.LogSquared.FrameRAM.CascadeDualControl

@[expose] public section

/-! # Additive prime dimensions pay for successive strict requests -/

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
structure StrictBill (c : Control) (w m : ℕ) (s : List Ticket) : Prop where
  valid : ∀ t ∈ s, c.legal t
  cost : debit s ≤ c.x.allowance w m

namespace StrictBill
variable {c : Control} {w m n : ℕ} {s t : List Ticket}

theorem empty : StrictBill c w m [] := ⟨by simp, Nat.zero_le _⟩

theorem mono (h : StrictBill c w m s) (e : m ≤ n) : StrictBill c w n s :=
  ⟨h.valid,h.cost.trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left e 2)))⟩

theorem append (h : StrictBill c w m s) (k : StrictBill c w n t) :
    StrictBill c w (m+n) (s++t) := by
  constructor
  · intro x hx
    exact (List.mem_append.mp hx).elim (h.valid x) (k.valid x)
  unfold debit
  rw [List.map_append,List.sum_append]
  refine (Nat.add_le_add h.cost k.cost).trans ?_
  unfold Rate.allowance
  rw [← Nat.mul_add,← Nat.add_mul]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_right
  rw [add_sq]
  exact Nat.add_le_add_right (Nat.le_add_right _ _) _

theorem close (h : StrictBill c w m s) (v : Node) (y : v.Answer)
    (ans : answers y = v.solutions) (hr : 0 < c.x.r) (hw : w ≤ c.x.W)
    (old : v.v.d^2 * 2^(66*w) ≤ v.v.weight c.x.passive)
    (total : m ≤ 2 * levelLimit c.x.r w * v.v.d) : Exact c v y s :=
  ⟨ans,h.valid,c.x.transfer_one v hr hw old total h.cost⟩

end StrictBill
end Dual
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
