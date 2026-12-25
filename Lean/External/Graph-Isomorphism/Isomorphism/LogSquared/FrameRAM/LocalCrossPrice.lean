module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossJointRead
public import Isomorphism.LogSquared.FrameRAM.CascadeDualStrictBill

@[expose] public section

/-! # Combining the gate index and every central-fibre comparison -/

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
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open DualAxis GI.Service GI.LogSquared.Wide.Wire
open FrameTree FrameTree.Levels
namespace Cross
open ListedPair.Strata.Layout Cascade Cascade.Dual GI.Position.Batches.Mixed

variable (c : Cross)
abbrev per := 2 * c.mass^3 * c.v.v.d
abbrev all := 2 * c.limit * c.v.v.d

theorem cube : c.mass^3 ≤ c.limit :=
  (Nat.le_mul_of_pos_left _ c.group.index_pos).trans c.limit_pay

theorem single_bound : c.per ≤ c.all :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ c.cube)

theorem all_bound (d : c.Split) : d.reps.length * c.per ≤ c.all := by
  unfold per all
  rw [← Nat.mul_assoc,Nat.mul_left_comm d.reps.length]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    ((Nat.mul_le_mul_right _ d.length).trans c.limit_pay))

theorem charge {g : Control} (hr : c.r = g.x.r) (hw : c.W = g.x.W)
    (hp : c.b.bitCost = g.x.passive) {s : List Ticket}
    (h : StrictBill g c.width c.all s) (u : c.v.Answer)
    (ok : answers u = c.v.solutions) : Exact g c.v u s := by
  apply h.close c.v u ok
  · exact hr ▸ Inventory.positive c.large
  · exact c.data.sum.trans_eq hw
  · rw [← hp]
    exact c.data.weight.symm.le
  · rw [← hr]

variable {z : α → Cross}
theorem Visible.massCap (h : Visible Γ z) :
    ∃ L, Num Γ L ∧ ∀ i, (z i).mass ≤ L i := by
  obtain ⟨n,hn,hb⟩ := h.funds.space
  refine ⟨_,Cap.fixed_power hn (4*changeRate+3072),fun i => ?_⟩
  exact (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans ((z i).cube.trans ((z i).fit (hb i)))
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
