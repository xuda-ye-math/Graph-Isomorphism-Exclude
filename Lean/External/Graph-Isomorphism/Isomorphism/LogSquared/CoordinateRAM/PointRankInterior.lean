module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankSplit

@[expose] public section

/-! # Return the entire label group at either endpoint of the rank interval -/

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

open GI.RAM.ShortRead GI.Position.Equalizer
namespace ProductRead
variable {x : α → PointBoard}

namespace Query
attribute [local instance] base extension
variable {q : α → Query}

open GI.FiniteAlgebra.Transport
theorem endpoint (h : Displayed Γ q) (edge : ∀ i, (q i).k = 0 ∨ (q i).k = (q i).n) :
    Computed Γ q := by
  refine ⟨_,whole h.board.names h.board.tests,?_⟩
  intro i
  have e := Stack.extreme (q i).b
    (GI.LogSquared.Positions.Mixed.Chart.productAction (q i).a.D (q i).model)
    (q i).left (q i).right (q i).left_injective (q i).right_injective (edge i)
  unfold wanted rowSolutions
  rw [e]
  change RightSet (listGroup (heavySeeds (q i).a.D).entries) 1 = Set.univ
  rw [(heavySeeds (q i).a.D).top]
  exact Set.eq_univ_of_forall (fun _ => Subgroup.mem_top _)

theorem scanReserve (h : Displayed Γ q) (t : ℕ) :
    ∃ m, Num Γ m ∧ ∀ i, 2^scanBits (q i).a.A (q i).a.w (q i).r t ≤ m i := by
  obtain ⟨a,ha,ea⟩ := h.board.budget.names
  obtain ⟨b,hb,eb⟩ := h.allowance
  refine ⟨_,Cap.fixed_power (ha.mul hb) (2*(t+1)+6),fun i => ?_⟩
  unfold scanBits
  rw [Nat.mul_comm (2*(t+1)+6),pow_mul,pow_add 2]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul (ea i) (eb i)) _

structure InteriorCase (t : ℕ) (z : Query) : Prop where
  positive : 0 < z.k
  proper : z.k < z.n
  large : z.Large
  labels : 2^scanBits z.a.A z.a.w z.r t < GI.LogSquared.Positions.Mixed.Chart.labelCount z.a.D
  radius : t < z.r
  active : rootCut z.a.D z.r t < initialMass z.a.D

def InteriorSolver (t : ℕ) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} (z : β → Query), Displayed Δ z →
    (∀ i, InteriorCase t (z i)) → Computed Δ z

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
