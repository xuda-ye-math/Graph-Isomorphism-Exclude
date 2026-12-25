module

public import GIMachine.WindowInput.Slice

@[expose] public section

/-!
# A private forward table and its degree

After isolation the table header is retained in register seven. The
input register has advanced by one whole permutation, including the
header even at degree zero.
-/

namespace GI.RAM.WindowInput

open Window

def pushDegree := Program.seq (copy 7 12 4) (.op (.push 12 false))

theorem pushDegree_run (n : ℕ) (s : State) (h₄ : s.reg 4 = []) (h₇ : s.reg 7 = ones n) :
    RunsTo pushDegree s (s.set 12 ((Codec.nat.put n).reverse ++ s.reg 12)) (13*n+5) := by
  have he := (copy_exec s (show 7 ≠ 12 by decide) (show 7 ≠ 4 by decide) (by decide) h₄).seq
    (Executes.op _ (.push 12 false))
  rw [Op.cost, Op.apply, State.set_here, State.set_set, h₇, ones_length] at he
  rw [nat_reverse,List.cons_append]
  exact he.within.mono (by omega)

def isolate := Program.seq (.seq (.seq count pushDegree) sliceEntries) (transfer 12 13)

theorem isolate_run {n : ℕ} (p : Table n) (w : Bits) (s : State)
    (h : s.reg 0 = (Codec.permutation n).put p ++ w)
    (h₂ : s.reg 2 = []) (h₄ : s.reg 4 = []) (h₇ : s.reg 7 = [])
    (h₁₂ : s.reg 12 = []) (h₁₃ : s.reg 13 = []) :
    RunsTo isolate s (((s.set 0 w).set 7 (ones n)).set 13 ((Codec.permutation n).put p))
      (56*(n+1)^2) := by
  rw [permutation_put,List.append_assoc,← labels_eq] at h
  have hc := (count_run n _ s h h₂ h₄ h₇).seq (pushDegree_run n _ (by simp [h₄]) (by simp))
  have hs := hc.seq
    (sliceEntries_run (values p) n (values_lt p) w _ (by simp) (by simp [values_length]))
  simp (disch := decide) only [set_order,State.set_set,State.set_other,State.set_here,
    h₁₂,List.append_nil,values_length,labels_eq,← List.reverse_append,← permutation_put] at hs
  rw [State.set_eq _ (show (s.set 0 w).reg 2 = [] from h₂)] at hs
  have ht := (transfer_exec (((s.set 0 w).set 7 (ones n)).set 12
    ((Codec.permutation n).put p).reverse) (show 12 ≠ 13 by decide)
    ((Codec.permutation n).put p).reverse (State.set_here ..)).within
  simp (disch := decide) only [List.reverse_reverse,List.length_reverse,State.set_set,
    State.set_other,h₁₃,List.append_nil] at ht
  rw [State.set_eq _ (show ((s.set 0 w).set 7 (ones n)).reg 12 = [] from h₁₂)] at ht
  have he := hs.seq ht
  refine he.mono ?_
  have hl := table_length p
  nlinarith

end GI.RAM.WindowInput
