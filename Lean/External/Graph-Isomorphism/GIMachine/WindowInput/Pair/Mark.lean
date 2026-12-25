module

public import GIMachine.WindowInput.Pair.Point
public import GIMachine.Encoding.Compare

@[expose] public section

/-!
# Writing the binary diagonal

The outer and inner counters are equal exactly on a diagonal position.
This computation uses only the original degree and does not inspect a
permutation or an ambient generator.
-/

namespace GI.RAM.WindowInput.Pair

open Window

def equalBit := onEqual 3 6 (.op (.push 1 true)) (.op (.push 1 false))

variable {n : ℕ}

theorem equalBit_run (s : State) (i j : Fin n)
    (hi : s.reg 3 = ones (i.val+1)) (hj : s.reg 6 = Codec.nat.put (j.val+1)) :
    RunsTo equalBit s (((s.set 3 []).set 6 []).set 1 (decide (i=j) :: s.reg 1)) (6*n+9) := by
  let u := (s.set 3 []).set 6 []
  have hb : RunsTo (if i.val+1 = j.val+1 then Program.op (.push 1 true) else .op (.push 1 false))
      u (u.set 1 (decide (i=j) :: s.reg 1)) 1 := by
    simp only [Nat.add_right_cancel_iff,← Fin.ext_iff]
    by_cases h : i = j
    · rw [ite_eq_left h,decide_eq_true h]
      exact (Executes.op _ _).within
    · rw [ite_eq_right h,decide_eq_false h]
      exact (Executes.op _ _).within
  exact (onEqual_exec (show 3 ≠ 6 by decide) hi hj hb).mono (by omega)

def markPoint := Program.seq counters (.seq (prependUnary 4 6) equalBit)

theorem markPoint_run (s : State) (i j : Fin n) (hi : s.reg 8 = ones (i.val+1))
    (hj : s.reg 2 = ones (j.val+1)) (he : emptyDigits s) :
    RunsTo markPoint s (s.set 1 (marked i j ++ s.reg 1)) (40*(n+1)) := by
  let u := (s.set 3 (ones (i.val+1))).set 4 (ones (j.val+1))
  have hc := prependUnary_exec u (show 4 ≠ 6 by decide) _ (State.set_here ..)
  rw [show u.reg 6 = [] from he.2.2.2,List.append_nil] at hc
  have hx := (counters_run s i j hi hj he).seq
    (hc.within.seq (equalBit_run _ i j (by simp [u]) (State.set_here ..)))
  simp (disch := decide) only [u,State.set_other,State.set_set,
    State.swap_set _ (show 6 ≠ 3 by decide),State.swap_set _ (show 4 ≠ 3 by decide),
    State.set_eq _ he.1, State.set_eq _ he.2.1,State.set_eq _ he.2.2.2] at hx
  exact hx.mono (by omega)

def marker := grid markPoint

theorem marker_run (n : ℕ) (s : State) (hd : s.reg 25 = ones n) (he : emptyDigits s)
    (h₂ : s.reg 2 = []) (h₈ : s.reg 8 = []) :
    RunsTo marker s (s.set 1 (gridBits (@marked n) ++ s.reg 1)) (80*(n+1)^3) := by
  have op : Cell s markPoint (@marked n) (40*(n+1)) :=
    fun t ht i j hi hj => markPoint_run t i j hi hj (emptyDigits_of_preserved he ht)
  refine (grid_run op hd he.2.2.1 h₂ h₈).mono ?_
  unfold fee
  ring_nf
  omega

end GI.RAM.WindowInput.Pair
