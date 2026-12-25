module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightDispatch

@[expose] public section

/-! # Budget all visits and requests by a fixed power of the chart bounds -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack

structure LightBudget (Γ : Formula.Context α) (x : α → PointBoard) : Prop where
  scale : Num Γ (fun i => (x i).u)
  names : ∃ m, Num Γ m ∧ ∀ i, (x i).costNames ≤ m i
  slots : ∃ v, Num Γ v ∧ ∀ i, 2 ^ (x i).u ≤ v i

namespace LightBudget
variable {x : α → PointBoard} {β : Type} {Δ : Formula.Context β}
    (h : LightBudget Γ x)
include h

theorem pull {e : β → α} (inc : Inclusion Γ Δ e) : LightBudget Δ (x ∘ e) := by
  obtain ⟨m,hm,hn⟩ := h.names
  obtain ⟨v,hv,hb⟩ := h.slots
  exact ⟨h.scale.weaken inc,⟨_,hm.weaken inc,fun i => hn (e i)⟩,
    ⟨_,hv.weaken inc,fun i => hb (e i)⟩⟩

theorem time : Num Γ (fun i => lightCap (x i).u) := by
  have a := Cap.log_num (h.scale.add (Num.const Γ 2))
  exact Cap.fixed_power a 2

end LightBudget

namespace LightCall
variable {q : α → LightCall}

theorem reserve (h : LightBudget Γ (fun i => (q i).a)) :
    ∃ n, Num Γ n ∧ ∀ i, (q i).root.cost ≤ n i := by
  obtain ⟨m,hm,hn⟩ := h.names
  obtain ⟨v,hv,hb⟩ := h.slots
  refine ⟨_,Cap.fixed_power ((Cap.fixed_power (hm.mul hv) 2).mul hv)
    Vector.State.totalFactor,fun i => (q i).price.trans ?_⟩
  unfold LightRAM.price
  rw [Nat.mul_comm, pow_mul, pow_add, Nat.mul_comm 2, pow_mul, pow_add]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.mul_le_mul (hn i) (hb i)) _) (hb i)) _

end LightCall

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
