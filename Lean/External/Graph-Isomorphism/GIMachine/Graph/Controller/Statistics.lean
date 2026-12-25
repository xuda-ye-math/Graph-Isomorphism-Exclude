module

public import GIMachine.Graph.Controller.Peak
public import GIMachine.Graph.Controller.Breadth
public import GIReduce.Graph.Controller.Statistics

@[expose] public section

/-!
# Computing the order and peak of one root

The root label in register 9 is not consumed. The two routines each
return one counter and restore their entire working area.
-/

namespace GI.RAM.GraphControl

open Gate GI.Graph.Search

variable {n table len : ℕ} {s : State} {r : Rows n}

structure Area (s : State) (table : ℕ) (r : Rows n) (len : ℕ) : Prop
    extends RowsAt s table r len where
  outer : s.reg 3 = []
  current : s.reg 17 = []
  future : s.reg 18 = []
  remaining : s.reg 19 = []
  accumulator : s.reg 22 = []
  record : s.reg 23 = []

theorem Area.set (h : Area s table r len) {i : ℕ} (hi : i = 9 ∨ 24 ≤ i)
    (word : Bits) : Area (s.set i word) table r len := by
  exact ⟨h.toRowsAt.set (by omega) _,(State.set_other _ (by omega) _).trans h.outer,
    (State.set_other _ (by omega) _).trans h.current,
    (State.set_other _ (by omega) _).trans h.future,
    (State.set_other _ (by omega) _).trans h.remaining,
    (State.set_other _ (by omega) _).trans h.accumulator,
    (State.set_other _ (by omega) _).trans h.record⟩

def runOrder (table : ℕ) : Program := .seq (component table) (.seq countOld (clear 17))
def orderFee (n len : ℕ) := 1 + componentFee n len + (1 + countOldFee n + (2*n+1))

theorem Area.order_run (h : Area s table r len) (a : Fin n) (ha : s.reg 9 = ones (a.val+1)) :
    RunsTo (runOrder table) s (s.set 22 (ones (componentSize r a))) (orderFee n len) := by
  have c := component_run h.toRowsAt a ha h.outer h.current h.future h.remaining
  let u := s.set 17 (List.ofFn (marks r a n))
  have ready : RowsAt u table r len := h.toRowsAt.set (i := 17) (by omega) _
  have sum := countOld_run ready (m := marks r a n) rfl (by simp [u,h.outer])
  rw [show u.reg 22 = [] by simp [u,h.accumulator],List.append_nil] at sum
  have clearMask := clear_exec (u.set 22 (ones (componentSize r a))) 17
    (List.ofFn (marks r a n)) rfl
  have restore : (u.set 22 (ones (componentSize r a))).set 17 [] =
      s.set 22 (ones (componentSize r a)) := by
    simp only [u,State.swap_set _ (show 22 ≠ 17 by decide),State.set_set,s.set_eq h.current]
  rw [restore,List.length_ofFn] at clearMask
  exact c.seq (sum.seq clearMask.within)

theorem Area.score_run (h : Area s table r len) (a : Fin n) (ha : s.reg 9 = ones (a.val+1)) :
    RunsTo (runPeak table) s (s.set 23 (ones (score r a))) (peakFee n len) :=
  runPeak_spec h.toRowsAt a ha h.outer h.current h.future h.remaining h.accumulator h.record

end GI.RAM.GraphControl
