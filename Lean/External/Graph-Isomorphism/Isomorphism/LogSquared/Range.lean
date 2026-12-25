module

public import GIModel.LogSquared
public import GIMachine.Execution
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The external bound and its polynomial window

Only the analysis of a natural-number budget uses real logarithms. Neither
the degree promise nor any real constant is part of a program's input.
-/

set_option autoImplicit false
namespace GI.LogSquared

variable {n d : ℕ}

/-- This form remains literal at degree one. The additive constant in the
squared logarithm is charged to the polynomial in the graph order. -/
theorem advertised_cost (a b : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d) :
    LogSquaredBudget a b n d ≤ d^(2*a*Nat.log 2 d) * n^(8*a+2*b) := by
  have upper : Nat.clog 2 (d+2) ≤ Nat.log 2 d + 2 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
    rw [pow_succ] at h
    rw [pow_add]
    norm_num
    omega
  have sq : (Nat.clog 2 (d+2))^2 ≤ 2*(Nat.log 2 d)^2 + 8 := by
    apply (Nat.pow_le_pow_left upper 2).trans
    set k := Nat.log 2 d
    rcases le_total k 2 with h | h <;> nlinarith
  have size : n+2 ≤ n^2 := by nlinarith
  calc
    LogSquaredBudget a b n d ≤ 2^(a*(2*(Nat.log 2 d)^2+8)) * (n^2)^b :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ sq))
        (Nat.pow_le_pow_left size _)
    _ = (2^Nat.log 2 d)^(2*a*Nat.log 2 d) * 2^(8*a) * (n^2)^b := by
      rw [show a*(2*(Nat.log 2 d)^2+8) = Nat.log 2 d * (2*a*Nat.log 2 d) + 8*a by ring,
        pow_add, pow_mul]
    _ ≤ d^(2*a*Nat.log 2 d) * n^(8*a) * (n^2)^b :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _) (Nat.pow_le_pow_left hn _))
    _ = _ := by rw [pow_add, pow_mul n 2 b, mul_assoc]

/-- A comparison of natural numbers at the exact real cutoff. -/
theorem window_factor (C : ℝ) (hn : 2 ≤ n) (hd : 1 ≤ d)
    (cut : (d : ℝ) ≤ (2 : ℝ) ^ (C * Real.sqrt (Real.logb 2 n))) :
    d^(Nat.log 2 d) ≤ n^⌈C^2⌉₊ := by
  have h2 : (1:ℝ) < 2 := by norm_num
  have pos : (0 : ℝ) < d := by positivity
  have base : (0 : ℝ) < n := by positivity
  have l : (Nat.log 2 d : ℝ) ≤ Real.logb 2 d := by
    rw [Real.le_logb_iff_rpow_le h2 pos, Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : d ≠ 0)
  have d0 : 0 ≤ Real.logb 2 d := (Nat.cast_nonneg _).trans l
  have n0 : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg h2 (by exact_mod_cast (by omega : 1 ≤ n))
  have r := (Real.logb_le_iff_le_rpow h2 pos).mpr cut
  suffices h : (d : ℝ)^(Nat.log 2 d) ≤ (n : ℝ)^⌈C^2⌉₊ by exact_mod_cast h
  rw [← Real.logb_le_logb h2 (by positivity) (by positivity), Real.logb_pow, Real.logb_pow]
  calc
    _ ≤ Real.logb 2 d ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right l d0
    _ ≤ (C * Real.sqrt (Real.logb 2 n))^2 := pow_le_pow_left₀ d0 r _
    _ = C^2 * Real.logb 2 n := by rw [mul_pow, Real.sq_sqrt n0]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) n0

theorem window_cost (a b : ℕ) (C : ℝ) (hn : 2 ≤ n)
    (cut : (d : ℝ) ≤ (2 : ℝ) ^ (C * Real.sqrt (Real.logb 2 n))) :
    LogSquaredBudget a b n d ≤ n^(⌈C^2⌉₊*(2*a) + (8*a+2*b)) := by
  by_cases hd : 1 ≤ d
  · have factor := Nat.pow_le_pow_left (window_factor C hn hd cut) (2*a)
    apply (advertised_cost a b hn hd).trans
    rw [pow_add n (⌈C^2⌉₊*(2*a)), pow_mul n _ (2*a), Nat.mul_comm (2*a) (Nat.log 2 d), pow_mul d]
    exact Nat.mul_le_mul_right _ factor
  · have low := advertised_cost a b hn (le_refl (1:ℕ))
    rw [one_pow, one_mul] at low
    exact ((LogSquaredBudget.mono le_rfl (by omega : d ≤ 1)).trans low).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))

def Advertised (p : RAM.Program) (a b : ℕ) : Prop :=
  ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (w : Bits), 2 ≤ n → 1 ≤ d →
    DegreeBound G d → DegreeBound H d → GraphEncoding G H w →
    FullAnswers p G H w (d^(2*a*Nat.log 2 d) * n^(8*a+2*b))

def PolynomialWindow (p : RAM.Program) (a b : ℕ) : Prop :=
  ∀ (C : ℝ) (n d : ℕ) (G H : SimpleGraph (Fin n)) (w : Bits),
    2 ≤ n → (d : ℝ) ≤ (2 : ℝ) ^ (C * Real.sqrt (Real.logb 2 n)) →
    DegreeBound G d → DegreeBound H d → GraphEncoding G H w →
    FullAnswers p G H w (n^(⌈C^2⌉₊*(2*a) + (8*a+2*b)))

theorem ranges {p : RAM.Program} {a b : ℕ} (h : FullBound p a b) :
    Advertised p a b ∧ PolynomialWindow p a b := by
  constructor
  · intro n d G H w hn hd g l enc
    obtain ⟨z,correct,run⟩ := h n d G H w g l enc
    exact ⟨z,correct,run.mono (advertised_cost _ _ hn hd)⟩
  · intro C n d G H w hn cut g l enc
    obtain ⟨z,correct,run⟩ := h n d G H w g l enc
    exact ⟨z,correct,run.mono (window_cost _ _ C hn cut)⟩

/-- The shifted form of the window also applies at n = 0 and n = 1. -/
theorem shifted_cost (a b : ℕ) (C : ℝ)
    (cut : Real.logb 2 ((d:ℝ)+2) ≤ C * Real.sqrt (Real.logb 2 ((n:ℝ)+2))) :
    LogSquaredBudget a b n d ≤ (n+2)^(⌈C^2⌉₊*(2*a) + (8*a+2*b)) := by
  have ext : LogSquaredBudget a b n d ≤ LogSquaredBudget a b (n+2) (d+2) :=
    LogSquaredBudget.mono (by omega) (by omega)
  apply ext.trans (window_cost a b C (by omega) ?_)
  push_cast
  exact (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (by positivity)).mp cut

/-- A single squared logarithm also absorbs the polynomial graph-order
factor when there is no degree promise. -/
theorem unrestricted_cost (a b n : ℕ) :
    LogSquaredBudget a b n n ≤ 2^((a+b)*(Nat.clog 2 (n+2))^2) := by
  have small : n+2 ≤ 2^((Nat.clog 2 (n+2))^2) := by
    have bound := Nat.le_pow_clog (by decide : 1 < 2) (n+2)
    apply bound.trans (Nat.pow_le_pow_right (by decide) ?_)
    exact Nat.le_self_pow (by decide) _
  unfold LogSquaredBudget
  rw [Nat.add_mul, pow_add, Nat.mul_comm b, pow_mul 2 _ b]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _)

def ShiftedWindow (p : RAM.Program) (a b : ℕ) : Prop :=
  ∀ (C : ℝ) (n d : ℕ) (G H : SimpleGraph (Fin n)) (w : Bits),
    Real.logb 2 ((d:ℝ)+2) ≤ C * Real.sqrt (Real.logb 2 ((n:ℝ)+2)) →
    DegreeBound G d → DegreeBound H d → GraphEncoding G H w →
    FullAnswers p G H w ((n+2)^(⌈C^2⌉₊*(2*a) + (8*a+2*b)))

def Unrestricted (p : RAM.Program) (a b : ℕ) : Prop :=
  ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (w : Bits), GraphEncoding G H w →
    FullAnswers p G H w (2^((a+b)*(Nat.clog 2 (n+2))^2))

theorem consequences {p : RAM.Program} {a b : ℕ} (h : FullBound p a b) :
    ShiftedWindow p a b ∧ Unrestricted p a b := by
  constructor
  · intro C n d G H w cut g l enc
    obtain ⟨z,correct,run⟩ := h n d G H w g l enc
    exact ⟨z,correct,run.mono (shifted_cost _ _ C cut)⟩
  · intro n G H w hw
    have deg (X : SimpleGraph (Fin n)) : DegreeBound X n := by
      intro i
      simpa using Set.ncard_le_card (X.neighborSet i)
    obtain ⟨z,correct,run⟩ := h n n G H w (deg G) (deg H) hw
    exact ⟨z,correct,run.mono (unrestricted_cost _ _ n)⟩

end GI.LogSquared
