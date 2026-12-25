module

public import GIMachine.Graph.Controller.Grow
public import GIMachine.Graph.Controller.Sum

@[expose] public section

/-!
# Counting edges from the current mask to its complement

Register 22 accumulates the count. The two nested loops use one-based
vertex labels in registers 2 and 3, as required by the row lookup gate.
-/

namespace GI.RAM.GraphControl

open Gate GI.Graph.Search

variable {n table len : ℕ} {s : State} {r : Rows n} {m : Mask n}

def crosses (table : ℕ) : Gate :=
  both (negate (skipPredecessor table)) (negate (marked 17 3))

def countIn (table : ℕ) : Program := countTrue 7 2 6 22 (crosses table)
def countFlags (table : ℕ) : Program := tabulate 7 3 6 (countIn table)

def crossesFee (n len : ℕ) := predecessorFee n len + (32*n+16)
def countInFee (n len : ℕ) := tableFee n (crossesFee n len + 1)
def countFlagsFee (n len : ℕ) := tableFee n (countInFee n len)

theorem crosses_spec (h : RowsAt s table r len) (hm : s.reg 17 = List.ofFn m)
    (y : Fin n) (hy : s.reg 3 = ones (y.val+1)) (x : Fin n) :
    Holds (crosses table) (s.set 2 (ones (x.val+1))) (crossingBit r m x y)
      (crossesFee n len) := by
  have prefixTest := (predecessor_spec h m hm y hy x).negate
  have tailTest := (marked_spec (h.toScratch.set (i := 2) (by unfold external; decide)
    (ones (x.val+1))) (table := 17) (key := 3)
    (by unfold external; decide) (by unfold external; decide) y m
    (by simp [hm]) (by simp [hy])).negate
  have eq : crossingBit r m x y = (!decide (unused r m y x) && !m y) := by
    simp [crossingBit,unused]
  rw [eq]
  exact prefixTest.both tailTest

theorem countIn_run (h : RowsAt s table r len) (hm : s.reg 17 = List.ofFn m)
    (y : Fin n) (hy : s.reg 3 = ones (y.val+1)) :
    RunsTo (countIn table) s
      (s.set 22 (ones (tally fun x => crossingBit r m x y) ++ s.reg 22)) (countInFee n len) := by
  apply countTrue_run _ _ h.order h.inner h.spare (by decide) (by decide) (by decide) (by decide)
  intro x tail
  exact crosses_spec (h.set (i := 22) (by omega) tail) (m := m)
    (by simp [hm]) y (by simp [hy]) x

theorem countFlags_run (h : RowsAt s table r len) (hm : s.reg 17 = List.ofFn m)
    (h₃ : s.reg 3 = []) :
    RunsTo (countFlags table) s (s.set 22 (ones (flags r m) ++ s.reg 22)) (countFlagsFee n len) := by
  apply sum_run _ _ h.order h₃ h.spare (by decide) (by decide) (by decide) (by decide)
  intro y tail
  let u := (s.set 22 tail).set 3 (ones (y.val+1))
  have hu : RowsAt u table r len :=
    (h.set (i := 22) (by omega) _).set (i := 3) (by omega) _
  have result := countIn_run hu (m := m) (by simp [u,hm]) y rfl
  unfold u at result
  rw [State.set_other _ (by decide : 22 ≠ 3), State.set_here,
    State.swap_set _ (by decide : 3 ≠ 22), State.set_set] at result
  exact result

end GI.RAM.GraphControl
