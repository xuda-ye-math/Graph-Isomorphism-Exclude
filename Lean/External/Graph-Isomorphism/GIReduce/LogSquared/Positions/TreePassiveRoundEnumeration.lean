module

public import GIReduce.LogSquared.Positions.TreePassiveRoundFirstScan

@[expose] public section

/-!
# Total solvable terminal calls including enumeration after the eighth change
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

variable (K : PanelKit p) (hs : Group.IsSolvable (perm x.incl).toPerm.range)

def InitialFamily.terminalList : List ℕ :=
  let v := A.instanceOf x
  let S := firstState v A.prime A.small (A.tuned x) rfl
  leaves K S.window.threshold 8 0 rfl v hs (panelBases v) (fun _ => S)
    (initial_round v rfl) (by omega) 1

def terminalRate (C : ℕ) := finalRate + scanAllowance 8 + firstScanRate C

theorem InitialFamily.terminals :
    (A.terminalList x K hs).length ≤
      2^(terminalRate C * (A.widthSum+r^2)) * (A.run x K hs).2.length := by
  let v := A.instanceOf x
  let S := firstState v A.prime A.small (A.tuned x) rfl
  let f := A.widthSum + r^2
  let H := terminalRate C * f
  have hw : finalRate * A.widthSum ≤ H :=
    Nat.mul_le_mul ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  have hi : A.limits.M ≤ H :=
    (Nat.le_add_right _ _).trans ((A.first_scan_bound x).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
  have he : Scans 8 A.widthSum r H :=
    scans_of_rate (Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
  exact leaves_paid K S.window.threshold 8 0 rfl hw v hs (panelBases v)
    (fun _ => S) (initial_round v rfl) (by omega) (a := 1) (fun _ => rfl) le_rfl le_rfl hi he

theorem InitialFamily.terminal_count :
    (A.terminalList x K hs).length ≤
      m^2 * 2^((terminalRate C + entryRate C) * (A.widthSum+r^2)) := by
  refine (A.terminals x K hs).trans ((Nat.mul_le_mul_left _ (A.visits x K hs).2).trans_eq ?_)
  rw [mul_left_comm,← pow_add,add_mul]

end Passive

end Mixed
end GI.LogSquared.Positions
end

