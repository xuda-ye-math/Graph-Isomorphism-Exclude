module

public import GIMachine.First.Compiler.Actual
public import GIMachine.First.Matrix.Run

@[expose] public section

/-!
# The fixed Schreier program with its sharper trace estimate

For this program the local trace is at most sixteen times a fourth
power. Carrying the coefficient through compilation saves one full
input power before the compiler's simulation overhead.
-/

noncomputable section

namespace GI.RAM.First.Actual

open GI.Faithful WindowInput.Pair Request

variable {p x : ℕ} (k : ℕ)
    (ps : List (Window.Table p × Window.Table x)) (col : Fin x → ℕ)

def point (p x m b c : ℕ) := 26*x+49*b+44+(1+effortStart p x m+c)

def work (p x m b : ℕ) :=
  point p x m b (Compiler.actualFee k * volume p x m ^ 480)

theorem step (s : State) (he : low s) (hf : high k s) :
    Cell (Request.prepared ps col s) (Entry.program cellSolver k)
      (fun i j => (Payload.cosetCodec p).option.put (cell ps col i j))
      (work k p x ps.length (vector col).length) := by
  intro t ht i j hi hj
  have hd : Entry.empty t := by
    intro r hr hl h₈
    rw [ht r hr h₈]
    simp (disch := omega) only [Request.prepared,Request.fixed,State.set_other,he r (by omega)]
  have hp : (Compiler.ports k).ready t := by
    refine ⟨hd 9 (by decide) (by decide) (by decide),hd 10 (by decide) (by decide) (by decide),?_⟩
    intro r hr
    change 30+k ≤ r at hr
    rw [ht r (by omega) (by omega)]
    simp (disch := omega) only [Request.prepared,Request.fixed,State.set_other,hf _ hr]
  have hv : t.reg 28 = vector col := ht 28 (by decide) (by decide)
  apply Colour.compare_run col i j t hv hi hj hd.digits (hd 7 (by decide) (by decide) (by decide))
  simp only [cell]
  split
  · exact (start_run ps i j t hi hj (ht 27 (by decide) (by decide)) hd.digits hp.1).seq
      (Compiler.prepared_run k ps i j hp fun r hr hl h₈ _ => hd _ hr hl h₈)
  · exact (Executes.op t (.push 1 false)).within.mono (by simp only [Op.cost]; omega)

def matrix (k : ℕ) := Matrix.program cellSolver k

theorem matrix_run (s : State) (he : low s) (hf : high k s) :
    RunsTo (matrix k) (Request.prepared ps col s)
      ((Request.prepared ps col s).set 1 (Matrix.bits ps col))
      (Matrix.effort x (work k p x ps.length (vector col).length)) := by
  have hr := Matrix.writeMatrix_run (Payload.cosetCodec p).option (cell ps col) _
    (step k ps col s he hf) rfl (he 2 (by decide)) (he 3 (by decide))
    (he 5 (by decide)) (he 8 (by decide))
  rw [show (Request.prepared ps col s).reg 1 = [] from he 1 (by decide),List.append_nil] at hr
  exact hr

end GI.RAM.First.Actual
