module

public import Isomorphism.First.Alternative.Direct.Log
public import GITheory.Bound.Cost.Scale

@[expose] public section

/-!
# Reading a size without consuming the packet

The same code reads the first unary field of the faithful packet and
the unary degree parameter. Its price is independent of the suffix.
-/

namespace GI.RAM.WindowGuard

open Window

def readSize (i : ℕ) : Program :=
  .seq (readUnary i 3) (.seq (copy 3 4 5)
    (.seq (prependUnary 4 i) (.op (.push 3 true))))

theorem readSize_run (i n : ℕ) (w : Bits) (s : State)
    (hi : i ≠ 3) (hj : i ≠ 4) (hk : i ≠ 5) (h : s.reg i = Codec.nat.put n ++ w)
    (h₃ : s.reg 3 = []) (h₄ : s.reg 4 = []) (h₅ : s.reg 5 = []) :
    Executes (readSize i) s (s.set 3 (ones (n+1))) (22*n + 13) := by
  have h₁ := readUnary_exec s hi n w h
  rw [h₃, List.append_nil] at h₁
  have h₂ := copy_exec ((s.set i w).set 3 (ones n))
    (show 3 ≠ 4 by decide) (show 3 ≠ 5 by decide) (by decide)
    (by simp [h₅, hk.symm])
  rw [State.set_here, ones_length, State.set_other _ (show 4 ≠ 3 by decide),
    State.set_other _ hj.symm, h₄, List.append_nil] at h₂
  have he := h₁.seq (h₂.seq ((prependUnary_exec _ hj.symm n (State.set_here ..)).seq
    (Executes.op _ (.push 3 true))))
  simp (disch := decide) only [Op.cost, Op.apply, State.set_other _ hi, State.set_other _ hj,
    State.set_other, State.set_here, State.swap_set _ hi.symm,
    State.swap_set _ hj.symm, State.swap_set _ (show 4 ≠ 3 by decide), State.set_set,
    State.set_eq _ h] at he
  rw [State.set_eq _ (show (s.set 3 (true :: ones n)).reg 4 = [] from h₄)] at he
  rw [show 22*n+13 = 1+(4*n+3)+(1+(13*n+3)+(1+(5*n+3)+1)) by omega, ones_succ]
  exact he

def logSize (i : ℕ) : Program := .seq (readSize i) logarithm

theorem logSize_run (i n : ℕ) (w : Bits) (s : State)
    (hi : i ≠ 3) (hj : i ≠ 4) (hk : i ≠ 5) (h : s.reg i = Codec.nat.put n ++ w)
    (h₃ : s.reg 3 = []) (h₄ : s.reg 4 = []) (h₅ : s.reg 5 = []) (ho : s.reg 25 = []) :
    RunsTo (logSize i) s (s.set 25 (ones (Nat.clog 2 (n+2)))) (58*n + 51) := by
  have he := (readSize_run i n w s hi hj hk h h₃ h₄ h₅).within.seq
    (logarithm_run (n+1) _ (State.set_here ..) h₄ h₅)
  rw [State.set_set, State.set_eq _ h₃, State.set_other _ (show 25 ≠ 3 by decide),
    ho, List.append_nil] at he
  exact he.mono (by omega)

theorem logSize_le (n : ℕ) : Nat.clog 2 (n+2) ≤ n+1 :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Binary.succ_le_pow (n+1))

end GI.RAM.WindowGuard
