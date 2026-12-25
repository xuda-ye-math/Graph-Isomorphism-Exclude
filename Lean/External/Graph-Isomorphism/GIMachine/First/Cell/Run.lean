module

public import GIMachine.First.Cell.Start
public import GIMachine.First.Cell.Compare
public import GIMachine.First.Compiler.Feed

@[expose] public section

/-!
# Computing one encoded matrix entry

The two visible colours decide whether to call the transport computation.
A failed colour test writes the absent tag immediately.
-/

noncomputable section

namespace GI.RAM.First.Entry

open GI.Faithful

variable {p x : ℕ} (C : CellSolver) (k : ℕ)

def empty (s : State) := ∀ i, 3 ≤ i → i ≤ 12 → i ≠ 8 → s.reg i = []

theorem empty.digits {s : State} (h : empty s) : WindowInput.emptyDigits s := by
  unfold WindowInput.emptyDigits
  repeat' first | exact h _ (by decide) (by decide) (by decide) | constructor

def submit := Program.seq Request.start (Compiler.feed C k)

def price (p x m : ℕ) := 1 + Request.effortStart p x m +
  Compiler.fee C k * volume p x m ^ Compiler.exponent C

theorem submit_run (ps : List (Window.Table p × Window.Table x)) (i j : Fin x)
    (s : State) (hi : s.reg 8 = ones (i.val+1)) (hj : s.reg 2 = ones (j.val+1))
    (h : s.reg 27 = Request.args ps) (he : empty s) (hf : high k s) :
    RunsTo (submit C k) s (s.set 1
      ((Payload.cosetCodec p).option.put (transport ps i j) ++ s.reg 1))
      (price C k p x ps.length) := by
  have h₉ := he 9 (by decide) (by decide) (by decide)
  have hr := (Request.start_run ps i j s hi hj h he.digits h₉).seq
    (Compiler.feed_run C k ps i j _ (State.set_here ..)
      (by
        intro t ht hl h₈ hn
        rw [State.set_other _ hn]
        exact he _ ht hl h₈)
      (by
        intro t ht
        rw [State.set_other _ (show t ≠ 9 by omega)]
        exact hf _ ht))
  rw [State.set_set,State.set_eq _ h₉,State.set_other _ (show 1 ≠ 9 by decide)] at hr
  exact hr

def program := Colour.compare (submit C k) (.op (.push 1 false))

def effort (p x m b : ℕ) := 26*x+49*b+44+price C k p x m

theorem run (ps : List (Window.Table p × Window.Table x)) (col : Fin x → ℕ) (i j : Fin x)
    (s : State) (hi : s.reg 8 = ones (i.val+1)) (hj : s.reg 2 = ones (j.val+1))
    (h : s.reg 27 = Request.args ps) (hc : s.reg 28 = Request.vector col)
    (he : empty s) (hf : high k s) :
    RunsTo (program C k) s (s.set 1
      ((Payload.cosetCodec p).option.put (cell ps col i j) ++ s.reg 1))
      (effort C k p x ps.length (Request.vector col).length) := by
  apply Colour.compare_run col i j s hc hi hj he.digits (he 7 (by decide) (by decide) (by decide))
  rw [cell]
  split
  · exact submit_run C k ps i j s hi hj h he hf
  · exact (Executes.op s (.push 1 false)).within.mono (by simp only [Op.cost,price]; omega)

end GI.RAM.First.Entry
