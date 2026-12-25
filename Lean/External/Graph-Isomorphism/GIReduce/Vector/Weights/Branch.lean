module

public import GIReduce.Vector.Weights.OrbitPrice
public import GITheory.Vector.Recursion.Product
public import GIReduce.Position.Budget.CellPrices

@[expose] public section

/-!
# Shared bound for all vector children

A factor of the orbit volume is paid for each of the two batch
coordinates. The current potential therefore occurs squared. No
factor from auxiliary span alignment appears in this estimate.
-/

namespace GI.Position.Batches.Mixed.Vector

open GI.Tables GI.Selection GI.Primitive BudgetTest

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ} [Group G] [DecidableEq ι]
  [Field F]

namespace State

variable {W : Plan ι t} (z : State.{u} G P F W)

def perEntry := Presentation.calls W.s (z.seed.card+t)
def branches := z.p.points.length^2*z.perEntry

def localFactor := 600006+vectorConstant
def branchFactor := 2*1200017+localFactor

noncomputable def bank := z.potential^2 * 2^(branchFactor*z.available)

theorem bank_pos : 0 < z.bank :=
  Nat.mul_pos (Nat.pow_pos z.potential_pos) (Nat.pow_pos (by decide))

theorem row_calls (B : Finset z.N.X) (hb : B ∈ z.p.points) :
    Presentation.calls W.s B.card ≤ z.perEntry :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (z.row_size hb))

theorem entry_le : z.perEntry ≤ 2^(localFactor*z.cost) := by
  have hb : 48^(z.seed.card+t) ≤ 2^(600006*z.cost) := by
    refine (Nat.pow_le_pow_left (show 48 ≤ 2^6 by decide) _).trans ?_
    rw [← pow_mul,show 600006 = 6*100001 by decide,mul_assoc]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ z.level_time)
  unfold perEntry Presentation.calls localFactor
  rw [add_mul,pow_add 2]
  exact Nat.mul_le_mul hb (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ z.quartic_le))

variable [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] [Finite G]
variable (i : z.p.Index) (q : z.N.Vector z.p i) (h : z.N.Valid z.p i q)
  (a : z.N.Coefficients z.p i q)

theorem bank_step : z.branches * (z.descend i q h a).bank ≤ z.bank :=
  combine_step (combine_pairs (le_refl z.branches) (z.roster_price i q h a) z.entry_le)
    (z.pay_child i q h a)

end State
end GI.Position.Batches.Mixed.Vector
