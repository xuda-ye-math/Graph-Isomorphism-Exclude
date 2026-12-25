module

public import GIMachine.Graph.Controller.Crossing

@[expose] public section

/-!
# Measuring a layer

The caller counts all marked vertices and flags in one unary
accumulator. Register 23 keeps the largest measurement so far.
The comparison consumes only the new count.
-/

namespace GI.RAM.GraphControl

open Gate GI.Graph.Search

variable {n table len : ℕ} {s : State} {r : Rows n} {m : Mask n}

def countOld : Program := countTrue 7 3 6 22 (marked 17 3)
def measure (table : ℕ) : Program := .seq (countFlags table) countOld
def recordSize (table : ℕ) : Program := .seq (measure table) (maximum 22 23 4 6)

def countOldFee (n : ℕ) := tableFee n (32*n+16+1)
def measureFee (n len : ℕ) := 1 + countFlagsFee n len + countOldFee n
def recordFee (n len : ℕ) := 1 + measureFee n len + (22*(n + n*n) + 7)

theorem countOld_run (h : RowsAt s table r len) (hm : s.reg 17 = List.ofFn m)
    (h₃ : s.reg 3 = []) :
    RunsTo countOld s (s.set 22 (ones (tally m) ++ s.reg 22)) (countOldFee n) := by
  apply countTrue_run _ _ h.order h₃ h.spare (by decide) (by decide) (by decide) (by decide)
  intro y tail
  have hc := (h.set (i := 22) (by omega) tail).set (i := 3) (by omega) (ones (y.val+1))
  exact marked_spec hc.toScratch (table := 17) (key := 3) (by unfold external; decide)
    (by unfold external; decide) y m (by simp [hm]) rfl

theorem measure_run (h : RowsAt s table r len) (hm : s.reg 17 = List.ofFn m)
    (h₃ : s.reg 3 = []) (h₂₂ : s.reg 22 = []) :
    RunsTo (measure table) s (s.set 22 (ones (size r m))) (measureFee n len) := by
  have first := countFlags_run h hm h₃
  rw [h₂₂, List.append_nil] at first
  have second := countOld_run (h.set (i := 22) (by omega) (ones (flags r m)))
    (m := m) (by simp [hm]) (by simp [h₃])
  rw [State.set_here, State.set_set, ← ones_add] at second
  exact first.seq second

theorem recordSize_run (h : RowsAt s table r len) (hm : s.reg 17 = List.ofFn m)
    (h₃ : s.reg 3 = []) (h₂₂ : s.reg 22 = []) (a : ℕ) (ha : s.reg 23 = ones a) :
    RunsTo (recordSize table) s (s.set 23 (ones (max (size r m) a))) (recordFee n len) := by
  have first := measure_run h hm h₃ h₂₂
  have next := maximum_exec (s.set 22 (ones (size r m))) (i := 22) (j := 23) (k := 4) (l := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (size r m) a
    rfl (by simp [ha]) (by simp [h.first]) (by simp [h.spare])
  rw [State.set_set, s.set_eq h₂₂] at next
  exact (first.seq next.within).mono (by have := size_bound r m; unfold recordFee; omega)

end GI.RAM.GraphControl
