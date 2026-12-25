module

public import GIMachine.First.Cell.Run
public import GIMachine.First.Matrix.Grid

@[expose] public section

/-!
# Exact serialization of the first matrix

The matrix is computed from the original list of paired generators.
The list order, matrix order and all codec headers are preserved.
-/

noncomputable section

namespace GI.RAM.First.Matrix

open GI.Faithful WindowInput.Pair Request

variable {p x : ℕ} (C : CellSolver) (k : ℕ)
    (ps : List (Window.Table p × Window.Table x)) (col : Fin x → ℕ)

def bits := (Tables.Packet.matrixCodec p x).put (cell ps col)

def program := writeMatrix (Entry.program C k)

def price (p x m b : ℕ) := effort x (Entry.effort C k p x m b)

theorem step (s : State) (he : low s) (hf : high k s) :
    Cell (Request.prepared ps col s) (Entry.program C k)
      (fun i j => (Payload.cosetCodec p).option.put (cell ps col i j))
      (Entry.effort C k p x ps.length (vector col).length) := by
  intro t ht i j hi hj
  apply Entry.run C k ps col i j t hi hj
  · rw [ht 27 (by decide) (by decide)]
    rfl
  · rw [ht 28 (by decide) (by decide)]
    rfl
  · intro r hr hl h₈
    rw [ht r hr h₈]
    simp (disch := omega) only [Request.prepared,Request.fixed,State.set_other,he r (by omega)]
  · intro r hr
    rw [ht r (by omega) (by omega)]
    simp (disch := omega) only [Request.prepared,Request.fixed,State.set_other,hf _ hr]

theorem run (s : State) (he : low s) (hf : high k s) :
    RunsTo (program C k) (Request.prepared ps col s) ((Request.prepared ps col s).set 1 (bits ps col))
      (price C k p x ps.length (vector col).length) := by
  have hr := writeMatrix_run (Payload.cosetCodec p).option (cell ps col) _
    (step C k ps col s he hf) rfl (he 2 (by decide)) (he 3 (by decide))
    (he 5 (by decide)) (he 8 (by decide))
  rw [show (Request.prepared ps col s).reg 1 = [] from he 1 (by decide),List.append_nil] at hr
  exact hr

end GI.RAM.First.Matrix
