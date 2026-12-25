module

public import Isomorphism.LogSquared.InternalRows
public import Isomorphism.LogSquared.RowTable

@[expose] public section

/-!
# Converting the scalar comparison ledger to the initial size

No new permutation source is computed. Both the weight and the local
dimension are paid for by the original module envelope.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Affine GI.LogSquared.Models
open GI.Vector.Source GI.Position.Batches
open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
variable {p d s k r : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (main : GI.CFSG)

open GI.LogSquaredBudget (sum product power constant)

def enlargeA (k : ℕ) := 1*k + (0+1*k)
def enlargeB (k : ℕ) := 2*k + (1+2*k+1)+1

omit [DecidableEq P] in
theorem enlarge (h : N.Envelope k s) : N.action.weight+(s+N.dimension) ≤
    LogSquaredBudget (enlargeA k) (enlargeB k) s d := by
  have hs : s ≤ LogSquaredBudget 0 1 s d := by
    simp only [LogSquaredBudget,zero_mul,pow_zero,one_mul,pow_one]
    exact Nat.le_add_right _ _
  have hv := Central.dimension h
  have hw : N.action.weight ≤ N.dimension := by rw [N.dimension_eq]; exact N.action.weight_le
  exact sum (hw.trans hv) (sum hs hv)

def perA (k i l : ℕ) := i + (enlargeA k + 0)*l
def perB (k l : ℕ) := 0 + (enlargeB k + 2 + 1)*l

omit [DecidableEq P] in
theorem convert_price (h : N.Envelope k s) (i l : ℕ) :
    LogSquaredBudget i l (N.action.weight+(s+N.dimension)) d ≤
      LogSquaredBudget (perA k i l) (perB k l) s d := by
  have hp : 2^(i*Nat.clog 2 (d+2)^2) ≤ LogSquaredBudget i 0 s d := by simp [LogSquaredBudget]
  exact product hp (power (sum (enlarge h) (constant 2 s d)) l)

end GI.LogSquared.Coordinates.Native
