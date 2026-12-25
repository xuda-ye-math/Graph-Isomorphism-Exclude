module

public import GIReduce.Algebra.Finite.Cost.Preimage.Trial

@[expose] public section

/-!
# Prime-power digits and lifting one component

All powers use binary multiplication programs. Even an unsuccessful
digit search returns an integer below the radix, so every subsequent
exponent respects the same size bound.
-/

namespace GI.FiniteAlgebra.ScalarProgram

open Transport

variable {G H : Type*} [Group G] [Group H] [DecidableEq H]

def logProgram (r : ℕ) : ℕ → H → H → Plan G H ℕ
  | 0, _, _ => .done 0
  | k+1, g, x =>
    (oneDigit r k g x).bind fun j =>
    (tpow g r).bind fun a =>
    (tpow g j).bind fun b =>
    (targetInv b).bind fun v =>
    (targetMul x v).bind fun y =>
    (logProgram r k a y).bind fun t => .done (j + r*t)

def stepUnits (s : ℕ) := digitUnits s + (powUnits s + (powUnits s + (1+1)))

theorem logProgram_spec (g x : H) {s r k : ℕ} (hp : 0 < r) (hr : r ≤ s) (hk : k ≤ s*s) :
    Computes (G := G) (logProgram r k g x) (digitLog r k g x) (k*stepUnits s) := by
  induction k generalizing g x with
  | zero => exact (Computes.done _).relax (Nat.zero_le _)
  | succ k ih =>
    have hl := (Nat.le_succ k).trans hk
    have hj := (digit_lt hp k g x).le.trans hr
    rw [logProgram,digitLog,Nat.succ_mul,add_comm (k*stepUnits s),stepUnits]
    simp only [add_assoc]
    refine (oneDigit_spec g x hr hl).bind ?_
    refine (target_power g (small hr)).bind ?_
    refine (target_power g (small hj)).bind ?_
    refine (Computes.targetInv _).bind ?_
    refine (Computes.target _ _).bind ?_
    rw [← div_eq_mul_inv]
    exact (ih _ _ hl).bind (b := 0) (Computes.done _)

def liftOne (t : ℕ) (a : G × H) (y : H) (r : ℕ) : Plan G H G :=
  let u := complementAt r t
  (tpow a.2 u).bind fun g =>
  (tpow y u).bind fun x =>
  (logProgram r (exponentAt r t) g x).bind fun j =>
  (spow a.1 u).bind fun b => spow b j

def liftOneUnits (s : ℕ) :=
  powUnits s + (powUnits s + (s*s*stepUnits s + (powUnits s + powUnits s)))

theorem liftOne_spec (a : G × H) (y : H) {s t r : ℕ} (ht : t ∣ s.factorial)
    (hr : r ∈ smallPrimes s) :
    Computes (liftOne t a y r) (liftAt t a y r) (liftOneUnits s) := by
  obtain ⟨hp,hl⟩ := mem_smallPrimes.mp hr
  have hu := divisor ((Nat.div_le_self t (r ^ exponentAt r t)).trans
    (Nat.le_of_dvd (Nat.factorial_pos _) ht))
  have hk := (exponentAt_le r t).trans (log_bound ht)
  unfold liftOne liftOneUnits
  refine (target_power a.2 hu).bind ?_
  refine (target_power y hu).bind ?_
  refine ((logProgram_spec _ _ hp.pos hl hk).relax (Nat.mul_le_mul_right _
    (show exponentAt r t ≤ s*s from hk))).bind ?_
  refine (source_power a.1 hu).bind ?_
  exact source_power _ ((digitLog_lt hp.pos _ _ _).trans (primary hl hk))

end GI.FiniteAlgebra.ScalarProgram
