module

public import GIMachine.Graph.Controller.Grow

@[expose] public section

/-!
# Computing an entire breadth-first layer

The next mask is tabulated separately. The old mask remains visible
throughout the sweep, including to vertices with larger labels.
-/

namespace GI.RAM.GraphControl

open Gate GI.Graph.Search

variable {n table len : ℕ} {s : State} {r : Rows n}

def writeSeed : Program := tabulate 7 3 6 ((equal 9 3).bit 17)
def update (table : ℕ) : Program := tabulate 7 3 6 ((testMark table).bit 18)
def replaceMask : Program := .seq (clear 17) (.seq (transfer 18 6) (transfer 6 17))
def expand (table : ℕ) : Program := .seq (update table) replaceMask

def initFee (n : ℕ) := tableFee n (32*n+18+1)
def expandFee (n len : ℕ) := 1 + tableFee n (testFee n len+1) + (12*n+5)

theorem writeSeed_run (h : RowsAt s table r len)
    (a : Fin n) (ha : s.reg 9 = ones (a.val+1)) (h₃ : s.reg 3 = []) (h₁₇ : s.reg 17 = []) :
    RunsTo writeSeed s (s.set 17 (List.ofFn (seed a))) (initFee n) := by
  have tests (y : Fin n) (tail : Bits) :
      Holds (equal 9 3) ((s.set 17 tail).set 3 (ones (y.val+1))) (seed a y) (32*n+18) := by
    have hc := ((h.set (i := 17) (by omega) tail).set (i := 3) (by omega) (ones (y.val+1)))
    have e := holds_equal hc.toScratch (i := 9) (j := 3) (x := a.val + 1) (y := y.val + 1)
      (by unfold external; decide) (by unfold external; decide) (by simp [ha]) rfl
    have eq : decide (a.val+1 = y.val+1) = seed a y := by simp [seed, Fin.ext_iff]
    rw [eq] at e
    exact e.mono (by omega)
  have tab := mask_run _ tests h.order h₃ h.spare (by decide) (by decide) (by decide) (by decide)
  rw [h₁₇,List.append_nil] at tab
  exact tab

theorem update_run (h : RowsAt s table r len)
    (m : Mask n) (hm : s.reg 17 = List.ofFn m) (h₃ : s.reg 3 = []) (h₁₈ : s.reg 18 = []) :
    RunsTo (update table) s (s.set 18 (List.ofFn (grow r m))) (tableFee n (testFee n len+1)) := by
  have tests (y : Fin n) (tail : Bits) :
      Holds (testMark table) ((s.set 18 tail).set 3 (ones (y.val+1))) (grow r m y)
        (testFee n len) := by
    have hc := ((h.set (i := 18) (by omega) tail).set (i := 3) (by omega) (ones (y.val+1)))
    exact testMark_spec hc m (by simp [hm]) y rfl
  have tab := mask_run _ tests h.order h₃ h.spare (by decide) (by decide) (by decide) (by decide)
  rw [h₁₈,List.append_nil] at tab
  exact tab

theorem replaceMask_exec (h₆ : s.reg 6 = []) (h₁₈ : s.reg 18 = [])
    (m t : Mask n) (hm : s.reg 17 = List.ofFn m) :
    Executes replaceMask (s.set 18 (List.ofFn t)) (s.set 17 (List.ofFn t)) (12*n+5) := by
  let z := (s.set 18 (List.ofFn t)).set 17 []
  have a := clear_exec (s.set 18 (List.ofFn t)) 17 (List.ofFn m) (by simp [hm])
  have b := transfer_exec z (show 18 ≠ 6 by decide) (List.ofFn t) (by simp [z])
  rw [show z.reg 6 = [] by simp [z,h₆], List.append_nil] at b
  have tst := a.seq (b.seq (transfer_exec _ (show 6 ≠ 17 by decide) _ (State.set_here ..)))
  simp [z, State.swap_set _ (show 17 ≠ 18 by decide), State.swap_set _ (show 17 ≠ 6 by decide),
    s.set_eq h₁₈, s.set_eq h₆] at tst
  rw [show 12*n+5 = 1 + (2*n+1) + (1 + (5*n+1) + (5*n+1)) by omega]
  exact tst

theorem expand_run (h : RowsAt s table r len) (m : Mask n)
    (hm : s.reg 17 = List.ofFn m) (h₃ : s.reg 3 = []) (h₁₈ : s.reg 18 = []) :
    RunsTo (expand table) s (s.set 17 (List.ofFn (grow r m))) (expandFee n len) :=
  (update_run h m hm h₃ h₁₈).seq (replaceMask_exec h.spare h₁₈ m _ hm).within

end GI.RAM.GraphControl
