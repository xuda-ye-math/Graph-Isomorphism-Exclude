module

public import GIReduce.LogSquared.Positions.TreePassiveRoundLeafRounds

@[expose] public section

/-!
# Bound the first cutoff including the unrounded batch scan term
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra Module FrameTree Discrepancy
variable {p r C : ℕ}

open GI.FiniteAlgebra.Transport FrameTree.Levels
variable [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y]
    {m : ℕ} {α : Type} (A : InitialFamily p r C)
    (x : Cyclic (ZMod p) (Full A.T Y) m α)

def firstScanRate (C : ℕ) := 6*C*256 + (C*512+1) + 1

private theorem first_scan {r t W A C : ℕ} (hr : 0 < r) (ht : 0 < t)
    (hu : t^8 ≤ 256*r) (hA : A*(r*(t+1)) ≤ C*512*r^2*W) :
    cutoff A (r*(t+1)) (C*t^7*r) + 4*t*(C*t^7*r) ≤ firstScanRate C*(W+r^2) := by
  have ht' : t*(C*t^7*r) ≤ C*256*r^2 := by
    calc
      _ = C*r*t^8 := by ring
      _ ≤ C*r*(256*r) := Nat.mul_le_mul_left _ hu
      _ = _ := by ring
  have he := (Nat.le_mul_of_pos_left (C*t^7*r) ht).trans ht'
  have hq := Levels.root hA
  have hM := cutoff_price A (r*(t+1)) (C*t^7*r)
  have h1 : 1 ≤ r^2 := Nat.pow_pos hr
  unfold firstScanRate
  nlinarith only [ht',he,hq,hM,h1,Nat.zero_le W,Nat.zero_le (C*W)]

omit [Fintype Y] [DecidableEq Y] in
include x in
theorem InitialFamily.first_scan_bound :
    A.limits.M + 4*A.limits.t*A.limits.a ≤ firstScanRate C*(A.widthSum+r^2) :=
  first_scan A.positive (eighth_bounds A.positive).1 (eighth_bounds A.positive).2
    (initial_charge (A.instanceOf x) A.initial (A.tuned x) rfl)

end Passive

end Mixed
end GI.LogSquared.Positions
end

