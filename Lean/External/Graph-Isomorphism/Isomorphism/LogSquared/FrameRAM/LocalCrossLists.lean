module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossIndex

@[expose] public section

/-! # Maintaining a complete coset cover at the true gate index -/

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
variable (c : Cross)

abbrev Split := CoverLists c.v c.group c.group.index

theorem index_le : c.group.index ≤ c.limit :=
  Outcome.gate_limit c.site c.projection c.pass c.account c.actual c.stripped c.A c.outcome
    (Nat.le_add_left _ _) (Nat.sqrt_pos.mpr (Inventory.positive c.large))

theorem fit {n : ℕ} (h : 2^(c.W+c.r^2) ≤ n) : c.limit ≤ n^(4*changeRate+3072) := by
  apply le_trans _ (Nat.pow_le_pow_left h _)
  rw [← pow_mul,Nat.mul_comm (c.W+c.r^2)]
  exact Nat.pow_le_pow_right (by decide)
    ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (c.data.sum.trans (Nat.le_add_right _ _))))

variable {z : α → Cross}
namespace Visible
variable (h : Visible Γ z)
include h

theorem index : Num Γ (fun i => (z i).group.index) := by
  obtain ⟨n,hn,hb⟩ := h.funds.space
  exact countIndex h.entry.toData _ h.gateTest (Cap.fixed_power hn (4*changeRate+3072))
    (fun i => (z i).index_le.trans ((z i).fit (hb i)))

theorem split :
    ∃ d : ∀ i, (z i).Split,
      PermList Γ (fun i => (d i).basis.map (z i).v.act) ∧
      PermList Γ (fun i => (d i).reps.map (z i).v.act) :=
  h.entry.toData.lists (fun i => (z i).group) h.gateTest
    (cap := fun i => (z i).group.index) h.index (fun _ => le_rfl)
end Visible
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
