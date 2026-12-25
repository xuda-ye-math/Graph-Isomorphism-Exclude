module

public import Isomorphism.LogSquared.CoordinateRAM.PointStackExact

@[expose] public section

/-! # Expose a numerical upper bound on the reached equal-rank charge -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack

variable {a : PointBoard} [Fintype a.I] {r : ℕ} {d : a.BranchPlan r}
    {u : Stored d} {w : ProductWork u}

namespace Setup
variable (s : Setup w) (l : Reached d) (g : l.Batch)

open GI.LogSquared.Positions.Mixed.Passive GI.LogSquared.Positions.Mixed.Passive.DualAxis

def cost (h : (s.task l g).same) :=
  let _ := s.prime
  let _ := s.finite
  let _ := s.algebra
  compareRowsCost a.D d.layout u.model s.basis (s.task l g).first ((s.task l g).second h)
    s.main s.covers s.polar

theorem allowance (h : (s.task l g).same) :
    s.cost l g h ≤ rowAllowance r (LinearLayout.mass a.A a.w) s.n s.e := by
  let _ := s.prime
  let _ := s.finite
  let _ := s.algebra
  have hn : (s.task l g).left.1 ≤ s.n := Stack.rank_le (s.task l g).left.2 s.basis
  have b := compareRows_bound a.D d.layout u.model s.basis (s.task l g).first
    ((s.task l g).second h) s.main s.covers s.polar hn
  rw [finrank_eq_card_basis s.field,Fintype.card_fin] at b
  exact b

def limitCost (m q n e : ℕ) :=
  (m * q * 2) ^ comparisonRate threshold highThreshold * (e*n^2+2)^184

theorem capped (h : (s.task l g).same) {m q : ℕ} (hm : a.costNames ≤ m)
    (hq : 2 ^ (r^2) ≤ q) : s.cost l g h ≤ limitCost m q s.n s.e := by
  apply (s.allowance l g h).trans
  unfold rowAllowance limitCost
  rw [Nat.mul_comm (comparisonRate threshold highThreshold),pow_mul,pow_add,
    pow_one,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right 2 (Nat.mul_le_mul hm hq)) _)

theorem limitRead {m q n e : α → ℕ} (hm : Num Γ m) (hq : Num Γ q) (hn : Num Γ n)
    (he : Num Γ e) : Num Γ (fun i => limitCost (m i) (q i) (n i) (e i)) :=
  (Cap.fixed_power ((hm.mul hq).mul (Num.const Γ 2)) (comparisonRate threshold highThreshold)).mul
    (Cap.fixed_power ((he.mul (Cap.fixed_power hn 2)).add (Num.const Γ 2)) 184)

end Setup

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
