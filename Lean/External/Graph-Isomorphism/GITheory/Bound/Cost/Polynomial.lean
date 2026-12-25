module

public import GITheory.Bound.Cost.Scale

@[expose] public section

/-!
# G3, I2, I4. Explicit two-variable polynomial bounds

A monomial stores only the two absolute exponents. A family of inputs can
therefore share one bound. Substitution tracks the scale used for requests
separately from the scale used for local work.
-/

namespace GI.Bound

structure Monomial where
  param : ℕ
  size : ℕ
  deriving DecidableEq, Repr

namespace Monomial

def eval (p : Monomial) (T N : ℕ) : ℕ := T ^ p.param * N ^ p.size

def product (p q : Monomial) : Monomial := ⟨p.param + q.param, p.size + q.size⟩

/-- Absorb the factor of two into the size exponent when `N ≥ 2`. -/
def plus (p q : Monomial) : Monomial :=
  ⟨max p.param q.param, max p.size q.size + 1⟩

def substitute (p q : Monomial) : Monomial :=
  ⟨p.param + q.param * p.size, q.size * p.size⟩

/-- Change the base from the request scale `P` to the work scale `F`. -/
def asWork (p : Monomial) : Monomial := ⟨64 * p.param, p.size⟩

variable {T U M N : ℕ}

theorem monotone (p : Monomial) (hT : T ≤ U) (hN : M ≤ N) :
    p.eval T M ≤ p.eval U N :=
  Nat.mul_le_mul (Nat.pow_le_pow_left hT _) (Nat.pow_le_pow_left hN _)

theorem mono_size (p : Monomial) (T : ℕ) (h : M ≤ N) : p.eval T M ≤ p.eval T N :=
  p.monotone le_rfl h

theorem pos (p : Monomial) (hT : 0 < T) (hN : 0 < N) : 0 < p.eval T N :=
  Nat.mul_pos (Nat.pow_pos hT) (Nat.pow_pos hN)

theorem product_eval (p q : Monomial) (T N : ℕ) :
    (p.product q).eval T N = p.eval T N * q.eval T N := by
  simp only [product, eval, Nat.pow_add]
  ac_rfl

theorem substitute_eval (p q : Monomial) (T N : ℕ) :
    (p.substitute q).eval T N = p.eval T (q.eval T N) := by
  simp only [substitute, eval, Nat.pow_add, Nat.mul_pow, Nat.pow_mul, Nat.mul_assoc]

theorem plus_eval (p q : Monomial) (hT : 0 < T) (hN : 2 ≤ N) :
    p.eval T N + q.eval T N ≤ (p.plus q).eval T N := by
  let m := max p.param q.param
  let n := max p.size q.size
  have hp : p.eval T N ≤ T ^ m * N ^ n :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hT (le_max_left _ _))
      (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hq : q.eval T N ≤ T ^ m * N ^ n :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hT (le_max_right _ _))
      (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  calc
    _ ≤ T ^ m * N ^ n + T ^ m * N ^ n := Nat.add_le_add hp hq
    _ = T ^ m * N ^ n * 2 := (Nat.mul_two _).symm
    _ ≤ T ^ m * N ^ n * N := Nat.mul_le_mul_left _ hN
    _ = _ := by rw [Nat.mul_assoc, ← Nat.pow_succ]; rfl

theorem work_eval (p : Monomial) {sc : Scales} (hd : 2 ≤ sc.d) (N : ℕ) :
    p.eval sc.P N ≤ p.asWork.eval sc.F N := by
  unfold asWork eval
  rw [Nat.pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (sc.P_le_F_pow hd) _)

theorem log_eval (p : Monomial) (sc : Scales) (N : ℕ) :
    Nat.clog 2 (p.eval sc.P N) ≤ sc.r ^ 2 * p.param + Nat.clog 2 N * p.size := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.pow_add, Nat.pow_mul, Nat.pow_mul 2 (Nat.clog 2 N)]
  exact p.mono_size sc.P (Nat.le_pow_clog (by decide) _)

/-- Enlarging an input to a fixed polynomial in `P,N` increases
`1 + log₂ N` by a factor bounded by a fixed power of `P`. -/
theorem log_substitute (p : Monomial) (sc : Scales) (h : M ≤ p.eval sc.P N) :
    Nat.clog 2 M + 1 ≤ sc.P ^ (p.param + p.size + 1) * (Nat.clog 2 N + 1) := by
  let L := Nat.clog 2 N + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hP := sc.P_pos
  have hr : sc.r ^ 2 ≤ sc.P := (Nat.lt_pow_self (by decide)).le
  have hp : sc.P ≤ sc.P * L := Nat.le_mul_of_pos_right _ hL
  have hx : Nat.clog 2 N ≤ sc.P * L :=
    le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ hP)
  have h₁ := le_trans (Nat.clog_mono_right 2 h) (p.log_eval sc N)
  have hc : p.param + p.size + 1 ≤ sc.P ^ (p.param + p.size) :=
    le_trans (Binary.succ_le_pow _) (Nat.pow_le_pow_left sc.two_le_P _)
  calc
    _ ≤ sc.P * L * p.param + sc.P * L * p.size + sc.P * L :=
      Nat.add_le_add (le_trans h₁ (Nat.add_le_add (Nat.mul_le_mul_right _ (le_trans hr hp))
        (Nat.mul_le_mul_right _ hx))) (Nat.mul_pos hP hL)
    _ = sc.P * L * (p.param + p.size + 1) := by rw [Nat.mul_succ (sc.P * L) (p.param + p.size), Nat.mul_add (sc.P * L) p.param p.size]
    _ ≤ sc.P * L * sc.P ^ (p.param + p.size) := Nat.mul_le_mul_left _ hc
    _ = _ := by rw [Nat.pow_succ]; unfold L; ac_rfl

end Monomial

/-- Bounds for one reduction, in the order local work, request count, request size. -/
structure Prices where
  work : Monomial
  calls : Monomial
  bits : Monomial
  deriving DecidableEq, Repr

namespace Prices

def thenRun (p q : Prices) : Prices where
  work := p.work.plus (p.calls.asWork.product (q.work.substitute p.bits.asWork))
  calls := p.calls.product (q.calls.substitute p.bits)
  bits := q.bits.substitute p.bits

theorem work_substitute (p q : Prices) {sc : Scales} (hd : 2 ≤ sc.d)
    {N : ℕ} (hn : 2 ≤ N) :
    p.work.eval sc.F N + p.calls.eval sc.P N * q.work.eval sc.F (p.bits.eval sc.P N)
      ≤ (p.thenRun q).work.eval sc.F N := by
  apply le_trans _ (Monomial.plus_eval _ _ sc.F_pos hn)
  rw [Monomial.product_eval, Monomial.substitute_eval]
  exact Nat.add_le_add_left
    (Nat.mul_le_mul (p.calls.work_eval hd N) (q.work.mono_size _ (p.bits.work_eval hd N))) _

theorem calls_substitute (p q : Prices) (sc : Scales) (N : ℕ) :
    p.calls.eval sc.P N * q.calls.eval sc.P (p.bits.eval sc.P N) =
      (p.thenRun q).calls.eval sc.P N := by
  rw [thenRun, Monomial.product_eval, Monomial.substitute_eval]

theorem bits_substitute (p q : Prices) (sc : Scales) (N : ℕ) :
    q.bits.eval sc.P (p.bits.eval sc.P N) = (p.thenRun q).bits.eval sc.P N :=
  (Monomial.substitute_eval _ _ _ _).symm

end Prices

end GI.Bound
