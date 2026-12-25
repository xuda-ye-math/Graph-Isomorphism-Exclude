module

public import GIMachine.First.Listed.Bank

@[expose] public section

/-!
# The header and stack registers of a listed branch

The first two unary numbers are the faithful degree and the number
of alternatives. The loop does not decrement either one. At exit
they are put back in front of the newly written answer stream.
-/

namespace GI.RAM.First.Listed

variable {i : ℕ} (s : State) (n : ℕ) (u : Bits)

theorem take_run (hi : i ≠ 0) (he : s.reg i = []) :
    RunsTo (readUnary 0 i) (s.set 0 (Codec.nat.put n ++ u))
      ((s.set i (ones n)).set 0 u) (4*n+3) := by
  have h := readUnary_exec (s.set 0 (Codec.nat.put n ++ u)) hi.symm n u rfl
  rw [State.set_set,State.set_other _ hi,he,List.append_nil,State.swap_set _ hi.symm] at h
  exact h.within

theorem put_run (hi : i ≠ 0) (he : s.reg i = []) :
    RunsTo (prependUnary i 0) ((s.set i (ones n)).set 0 u)
      (s.set 0 (Codec.nat.put n ++ u)) (5*n+3) := by
  have h := prependUnary_exec ((s.set i (ones n)).set 0 u) hi n (by simp [hi])
  rw [State.set_here,State.swap_set _ hi.symm,State.set_set,State.set_set,State.set_eq _ he] at h
  exact h.within

theorem park_run (deg : ℕ) (h₀ : s.reg 0 = []) (h₁ : s.reg 1 = [])
    (hx : s.reg (32+deg) = []) (hy : s.reg (33+deg) = []) :
    RunsTo (.seq (transfer 0 1) (transfer 1 (32+deg))) (s.set 0 u)
      (bank deg s u []) (10*u.length+3) := by
  have a := transfer_exec (s.set 0 u) (show 0 ≠ 1 by decide) u rfl
  rw [State.set_set,s.set_eq h₀,State.set_other _ (show 1 ≠ 0 by decide),h₁,List.append_nil] at a
  have b := transfer_exec (s.set 1 u.reverse) (show 1 ≠ 32+deg by omega) u.reverse rfl
  rw [State.set_set,s.set_eq h₁,State.set_other _ (by omega),hx,List.append_nil,
    List.reverse_reverse,List.length_reverse] at b
  rw [bank,List.reverse_nil,State.set_eq _ (show (s.set (32+deg) u).reg (33+deg) = [] by
    rw [State.set_other _ (by omega),hy])]
  exact (a.seq b).within.mono (by omega)

theorem unpark_run (deg : ℕ) (h₀ : s.reg 0 = [])
    (hx : s.reg (32+deg) = []) (hy : s.reg (33+deg) = []) :
    RunsTo (transfer (33+deg) 0) (bank deg s [] u) (s.set 0 u) (5*u.length+1) := by
  have a := transfer_exec (s.set (33+deg) u.reverse) (show 33+deg ≠ 0 by omega) u.reverse (State.set_here ..)
  rw [State.set_set,s.set_eq hy,State.set_other _ (by omega),h₀,List.append_nil,
    List.reverse_reverse,List.length_reverse] at a
  rw [bank,s.set_eq hx]
  exact a.within

def loaded (deg : ℕ) (s : State) (b : Bits) (p m : ℕ) :=
  ((s.set (30+(deg+20)) b).set (48+deg) (ones p)).set (49+deg) (ones m)

theorem loaded_reg {deg p m : ℕ} {b : Bits} (hi : i ≠ 48+deg) (hj : i ≠ 49+deg)
    (ht : i ≠ 30+(deg+20)) :
    (loaded deg s b p m).reg i = s.reg i := by
  rw [loaded,State.set_other _ hj,State.set_other _ hi,State.set_other _ ht]

end GI.RAM.First.Listed
