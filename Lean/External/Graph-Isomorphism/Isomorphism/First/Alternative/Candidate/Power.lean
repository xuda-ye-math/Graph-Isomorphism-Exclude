module

public import Isomorphism.First.Alternative.Direct.Compare

@[expose] public section

/-!
# Small fixed powers of a packet header

The input word is preserved. The counter in register 3 is multiplied
by the retained degree in register 25 a fixed number of times.
-/

namespace GI.RAM.WindowGuard

open Window

def multiply := Program.seq WindowInput.Pair.repeatBlock (transfer 4 3)

theorem multiply_run (n x : ℕ) (s : State) (hn : s.reg 25 = ones n)
    (hx : s.reg 3 = ones x) (h₄ : s.reg 4 = []) (h₅ : s.reg 5 = []) :
    RunsTo multiply s (s.set 3 (ones (n*x))) (24*(n+1)*(x+1)) := by
  have hm := WindowInput.Pair.repeatBlock_run n x s hn hx h₅
  rw [h₄, List.append_nil] at hm
  have he := hm.seq (transfer_exec _ (show 4 ≠ 3 by decide) _ (State.set_here ..))
  simp (disch := decide) only [set_order, State.set_set, State.set_here, State.set_other,
    ones_length, ones_reverse, List.append_nil] at he
  rw [State.set_eq _ (show (s.set 3 (ones (n*x))).reg 4 = [] from h₄)] at he
  exact he.within.mono (by nlinarith)

def raise : ℕ → Program
  | 0 => .skip
  | k+1 => .seq (raise k) multiply

theorem raise_run (n k : ℕ) (s : State) (hn : s.reg 25 = ones n)
    (hx : s.reg 3 = ones n) (h₄ : s.reg 4 = []) (h₅ : s.reg 5 = []) :
    RunsTo (raise k) s (s.set 3 (ones (n^(k+1)))) (25*k*(n+1)^(k+1) + 1) := by
  induction k with
  | zero =>
    rw [pow_one, State.set_eq _ hx, Nat.mul_zero, Nat.zero_mul, Nat.zero_add]
    exact (Executes.skip s).within
  | succ k ih =>
    have he := ih.seq (multiply_run n (n^(k+1)) _ hn (State.set_here ..) h₄ h₅)
    rw [State.set_set, ← Nat.pow_succ'] at he
    apply he.mono
    have h₁ : n^(k+1) + 1 ≤ (n+1)^(k+1) :=
      Nat.succ_le_of_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (Nat.succ_ne_zero _))
    have h₂ := Nat.mul_le_mul_left (24*(n+1)) h₁
    have h₃ := Nat.mul_le_mul_left (25*k)
      (Nat.pow_le_pow_right (by omega : 0 < n+1) (show k+1 ≤ k+1+1 by omega))
    have h₄' : 1 ≤ (n+1)^(k+1+1) := Nat.one_le_pow _ _ (by omega)
    rw [Nat.mul_assoc 24 _ ((n+1)^(k+1)), ← Nat.pow_succ', Nat.succ_eq_add_one] at h₂
    rw [Nat.mul_succ 25 k, Nat.add_mul]
    omega

def readBase (i : ℕ) : Program :=
  .seq (readSize i) (.seq (.op (.pop 3)) (copy 3 25 5))

theorem readBase_run (i n : ℕ) (w : Bits) (s : State)
    (hi : i ≠ 3) (hj : i ≠ 4) (hk : i ≠ 5) (h : s.reg i = Codec.nat.put n ++ w)
    (h₃ : s.reg 3 = []) (h₄ : s.reg 4 = []) (h₅ : s.reg 5 = []) (ho : s.reg 25 = []) :
    RunsTo (readBase i) s ((s.set 3 (ones n)).set 25 (ones n)) (35*n + 19) := by
  have ha := readSize_run i n w s hi hj hk h h₃ h₄ h₅
  have hb := Executes.op (s.set 3 (ones (n+1))) (.pop 3)
  simp only [Op.apply, Op.cost, State.set_here, ones_succ, List.tail_cons, State.set_set] at hb
  have hc := copy_exec (s.set 3 (ones n)) (show 3 ≠ 25 by decide)
    (show 3 ≠ 5 by decide) (by decide) h₅
  rw [State.set_here, State.set_other _ (show 25 ≠ 3 by decide), ho,
    List.append_nil, ones_length] at hc
  exact (ha.seq (hb.seq hc)).within.mono (by omega)

def power (i k : ℕ) := Program.seq (readBase i) (.seq (raise k) (clear 25))

theorem power_run (i k n : ℕ) (w : Bits) (s : State)
    (hi : i ≠ 3) (hj : i ≠ 4) (hk : i ≠ 5) (h : s.reg i = Codec.nat.put n ++ w)
    (h₃ : s.reg 3 = []) (h₄ : s.reg 4 = []) (h₅ : s.reg 5 = []) (ho : s.reg 25 = []) :
    RunsTo (power i k) s (s.set 3 (ones (n^(k+1)))) ((40 + 25*k)*(n+1)^(k+1)) := by
  have hb := readBase_run i n w s hi hj hk h h₃ h₄ h₅ ho
  have hr := raise_run n k ((s.set 3 (ones n)).set 25 (ones n))
    (State.set_here ..) (by simp) h₄ h₅
  have he := hb.seq (hr.seq (clear_exec _ 25 (ones n) (by simp)).within)
  simp (disch := decide) only [set_order, State.set_set, ones_length] at he
  rw [State.set_eq _ (show (s.set 3 (ones (n^(k+1)))).reg 25 = [] from ho)] at he
  rw [Nat.add_mul]
  exact he.mono (by have := Nat.le_self_pow (show k+1 ≠ 0 by omega) (n+1); omega)

end GI.RAM.WindowGuard
