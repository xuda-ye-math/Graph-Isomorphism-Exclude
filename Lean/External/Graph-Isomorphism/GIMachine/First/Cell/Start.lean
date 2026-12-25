module

public import GIMachine.First.Request.Prepare

@[expose] public section

/-!
# Constructing a single transport request

Copies of the descending counters are decremented before serialization
so that the closed computation receives zero-based indices.
-/

namespace GI.RAM.First.Request

open Window WindowInput

variable {p x : ℕ}

def index (r : ℕ) := Program.seq (.seq (copy r 3 5) (.op (.pop 3))) (writeNumber 9)

theorem index_run (r : ℕ) (h₁ : r ≠ 3) (h₂ : r ≠ 5) (i : Fin x) (s : State)
    (h : s.reg r = ones (i.val+1)) (he : emptyDigits s) :
    RunsTo (index r) s (s.set 9 (numeral i.val ++ s.reg 9)) (60*(x+1)^2) := by
  have hc := copy_exec s h₁ h₂ (show 3 ≠ 5 by decide) he.2.2.1
  rw [h,ones_length,he.1,List.append_nil,ones_succ] at hc
  have hp := hc.seq (Executes.op _ (.pop 3))
  simp only [Op.apply,Op.cost,State.set_here,List.tail_cons,State.set_set] at hp
  have hr := hp.within.seq (writeNumber_run 9 (by decide) _ _ (State.set_here ..)
    he.2.1 he.2.2.1 he.2.2.2 (by decide))
  rw [State.set_set,State.set_eq _ he.1,State.set_other _ (show 9 ≠ 3 by decide)] at hr
  have hq := Nat.pow_le_pow_left (by omega : i.val+1 ≤ x+1) 2
  exact hr.mono (by nlinarith [i.isLt])

def start := Program.seq (copy 27 9 5) (.seq (index 2) (index 8))

def effortStart (p x m : ℕ) := 1500*(p+x+1)^2*(m+1)

theorem start_run (ps : List (Window.Table p × Window.Table x)) (i j : Fin x)
    (s : State) (hi : s.reg 8 = ones (i.val+1)) (hj : s.reg 2 = ones (j.val+1))
    (h : s.reg 27 = args ps) (he : emptyDigits s) (h₉ : s.reg 9 = []) :
    RunsTo start s (s.set 9 (numeral i.val ++ (numeral j.val ++ args ps)))
      (effortStart p x ps.length) := by
  have hc := copy_exec s (show 27 ≠ 9 by decide) (show 27 ≠ 5 by decide)
    (by decide) he.2.2.1
  rw [h,h₉,List.append_nil] at hc
  have hr := hc.within.seq ((index_run 2 (by decide) (by decide) j (s.set 9 (args ps)) (by simp [hj]) he).seq
    (index_run 8 (by decide) (by decide) i _ (by simp [hi]) he))
  simp only [State.set_here,State.set_set] at hr
  refine hr.mono ?_
  have ha := args_length ps
  have hq := Nat.pow_le_pow_left (by omega : x+1 ≤ p+x+1) 2
  have hm := Nat.le_mul_of_pos_right ((p+x+1)^2) (by omega : 0 < ps.length+1)
  have hp : 0 < (x+1)^2 := by positivity
  rw [Nat.mul_assoc 100] at ha
  rw [effortStart,Nat.mul_assoc 1500]
  omega

end GI.RAM.First.Request
