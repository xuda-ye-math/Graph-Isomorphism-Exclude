module

public import GIMachine.First.Cell.Lookup

@[expose] public section

/-!
# Comparing two matrix colours

Both branches start in exactly the original state, which keeps the
Schreier program independent of the colour representation.
-/

namespace GI.RAM.First.Colour

open Request WindowInput WindowInput.Pair Window

variable {x : ℕ}

def fetch := Program.seq counters (.seq lookup (prependUnary 4 7))

theorem fetch_run (col : Fin x → ℕ) (i j : Fin x) (s : State)
    (h : s.reg 28 = vector col) (hi : s.reg 8 = ones (i.val+1))
    (hj : s.reg 2 = ones (j.val+1)) (he : emptyDigits s) (h₇ : s.reg 7 = []) :
    RunsTo fetch s ((s.set 3 (ones (col i))).set 7 (Codec.nat.put (col j)))
      (26*x+43*(vector col).length+35) := by
  let u := (s.set 3 (ones (i.val+1))).set 4 (ones (j.val+1))
  have hl := lookup_pair col i j u (by simp [u,h]) (by simp [u]) (by simp [u])
    he.2.2.1 he.2.2.2
  have hr := (counters_run s i j hi hj he).seq (hl.seq
    (prependUnary_exec _ (show 4 ≠ 7 by decide) (col j) (State.set_here ..)).within)
  simp (disch := decide) only [u,State.set_other,set_order,State.set_set,h₇,List.append_nil] at hr
  rw [State.set_eq _ (show (s.set 3 (ones (col i))).reg 4 = [] from he.2.1)] at hr
  exact hr.mono (by have := value_le col j; omega)

def compare (yes no : Program) := Program.seq fetch (onEqual 3 7 yes no)

theorem compare_run (col : Fin x → ℕ) (i j : Fin x) (s : State)
    (h : s.reg 28 = vector col) (hi : s.reg 8 = ones (i.val+1))
    (hj : s.reg 2 = ones (j.val+1)) (he : emptyDigits s) (h₇ : s.reg 7 = [])
    {yes no : Program} {t : State} {b : ℕ}
    (run : RunsTo (if col i = col j then yes else no) s t b) :
    RunsTo (compare yes no) s t (26*x+49*(vector col).length+44+b) := by
  let u := (s.set 3 (ones (col i))).set 7 (Codec.nat.put (col j))
  have hu : (u.set 3 []).set 7 [] = s := by
    simp only [u,State.swap_set _ (show 7 ≠ 3 by decide),State.set_set,
      State.set_eq _ he.1,State.set_eq _ h₇]
  have hr := (fetch_run col i j s h hi hj he h₇).seq
    (onEqual_exec (s := u) (x := col i) (y := col j) (yes := yes) (no := no)
      (t := t) (b := b) (show 3 ≠ 7 by decide) (by simp [u]) (by simp [u]) (by rw [hu]; exact run))
  exact hr.mono (by have := value_le col i; have := value_le col j; omega)

end GI.RAM.First.Colour
