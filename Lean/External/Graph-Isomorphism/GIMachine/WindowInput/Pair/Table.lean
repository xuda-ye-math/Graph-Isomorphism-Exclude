module

public import GIMachine.WindowInput.Pair.Point
public import GIMachine.WindowInput.Permutation

@[expose] public section

/-!
# Emitting a product permutation

An active input table is isolated in register thirteen. The same emitter
also accepts two active tables when constructing the shift.
-/

namespace GI.RAM.WindowInput.Pair

open Window

variable {n : ℕ} {s : State} {a b : Option ℕ} {p q : Table n}

def emit (a b : Option ℕ) := Program.seq (grid (point a b)) squareSize

theorem emit_run (hp : Stored s p a) (hq : Stored s q b) (hd : s.reg 25 = ones n)
    (he : emptyDigits s) (h₂ : s.reg 2 = []) (h₈ : s.reg 8 = []) :
    RunsTo (emit a b) s (s.set 1 ((Codec.permutation (n*n)).put (pairedTable p q) ++ s.reg 1))
      (200*(n+1)^4) := by
  have hg := grid_run (point_cell hp hq hd he) hd he.2.2.1 h₂ h₈
  have hr := hg.seq (squareSize_run n _ (by simp [hd]) (by simp [he.1])
    (by simp [he.2.1]) (by simp [he.2.2.1]))
  rw [State.set_here,State.set_set,coordinate_grid] at hr
  rw [permutation_put,List.append_assoc]
  refine hr.mono ?_
  unfold fee
  ring_nf
  omega

def active (left : Bool) (g : Table n) : Table (n*n) :=
  if left then pairedTable g 1 else pairedTable 1 g

def single (left : Bool) : Program :=
  if left then emit (some 13) none else emit none (some 13)

theorem single_run (left : Bool) (p : Table n) (s : State)
    (hp : s.reg 13 = (Codec.permutation n).put p) (hd : s.reg 25 = ones n)
    (he : emptyDigits s) (h₂ : s.reg 2 = []) (h₈ : s.reg 8 = []) :
    RunsTo (single left) s (s.set 1 ((Codec.permutation (n*n)).put (active left p) ++ s.reg 1))
      (200*(n+1)^4) := by
  have ha : Stored s p (some 13) := ⟨by decide,hp⟩
  have hi : Stored s (1 : Table n) none := rfl
  cases left
  · exact emit_run hi ha hd he h₂ h₈
  · exact emit_run ha hi hd he h₂ h₈

def retire := Program.seq (clear 7) (clear 13)

theorem retire_run (p : Table n) (s : State) (h₇ : s.reg 7 = ones n)
    (h₁₃ : s.reg 13 = (Codec.permutation n).put p) :
    RunsTo retire s ((s.set 7 []).set 13 []) (5*(n+1)^2) := by
  have he := (clear_exec s 7 (ones n) h₇).seq
    (clear_exec _ 13 ((Codec.permutation n).put p) (by simp [h₁₃]))
  rw [ones_length] at he
  exact he.within.mono (by have := table_length p; nlinarith)

def expand (left : Bool) := Program.seq isolate (.seq (single left) retire)

theorem expand_run (left : Bool) (p : Table n) (s : State) (w : Bits)
    (h : s.reg 0 = (Codec.permutation n).put p ++ w) (hd : s.reg 25 = ones n)
    (he : emptyTable s) :
    RunsTo (expand left) s ((s.set 0 w).set 1
      ((Codec.permutation (n*n)).put (active left p) ++ s.reg 1)) (270*(n+1)^4) := by
  obtain ⟨h₂,lo,h₇,hi,h₁₂,h₁₃⟩ := he
  have hr := (isolate_run p w s h h₂ lo.2.1 h₇ h₁₂ h₁₃).seq
    ((single_run left p (((s.set 0 w).set 7 (ones n)).set 13 ((Codec.permutation n).put p))
      (State.set_here ..) (by simp [hd]) lo (by simp [h₂])
      (by simp [hi.1])).seq (retire_run p _ (by simp) (by simp)))
  simp (disch := decide) only [State.set_other,State.swap_set _ (show 1 ≠ 7 by decide),
    State.swap_set _ (show 1 ≠ 13 by decide),State.swap_set _ (show 13 ≠ 7 by decide),
    State.set_set] at hr
  rw [State.set_eq _ (show (s.set 0 w).reg 7 = [] from h₇),
    State.set_eq _ (show (s.set 0 w).reg 13 = [] from h₁₃)] at hr
  refine hr.mono ?_
  ring_nf
  omega

end GI.RAM.WindowInput.Pair
