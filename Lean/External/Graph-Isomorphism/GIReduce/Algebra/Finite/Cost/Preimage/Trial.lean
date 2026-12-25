module

public import GIReduce.Algebra.Finite.Cost.Preimage.Power

@[expose] public section

/-!
# One prime digit by a bounded scan

The two primary powers are shared by all trials for a digit. The
returned value agrees with the first hit convention, including the
default zero when the trial list has no hit.
-/

namespace GI.FiniteAlgebra.ScalarProgram

variable {G H : Type*} [Group G] [Group H] [DecidableEq H]

def trial (g x : H) : List ℕ → Plan G H ℕ
  | [] => .done 0
  | j :: js =>
    (tpow g j).bind fun z =>
    (equal z x).bind fun b =>
      if b then .done j else trial g x js

theorem trial_spec (g x : H) (js : List ℕ) {s : ℕ} (hj : ∀ j ∈ js, j ≤ s) :
    Computes (G := G) (trial g x js)
      ((js.find? fun j => decide (g^j = x)).getD 0) (js.length * (powUnits s+1)) := by
  induction js with
  | nil => exact (Computes.done _).relax (Nat.zero_le _)
  | cons j js ih =>
    rw [trial,List.length_cons,Nat.succ_mul,add_comm,add_assoc]
    refine (target_power g (small (hj j List.mem_cons_self))).bind ?_
    refine (Computes.equal _ _).bind ?_
    by_cases h : g^j = x
    · simp only [h,decide_true,ite_true,List.find?_cons,Option.getD_some]
      exact (Computes.done _).relax (Nat.zero_le _)
    · simp only [h,decide_false,Bool.false_eq_true,ite_false,List.find?_cons]
      exact ih (fun i hi => hj i (List.mem_cons_of_mem _ hi))

def oneDigit (r k : ℕ) (g x : H) : Plan G H ℕ :=
  (tpow g (r^k)).bind fun a =>
  (tpow x (r^k)).bind fun b => trial a b (List.range r)

def digitUnits (s : ℕ) := powUnits s + (powUnits s + s*(powUnits s+1))

theorem oneDigit_spec (g x : H) {s r k : ℕ} (hr : r ≤ s) (hk : k ≤ s*s) :
    Computes (G := G) (oneDigit r k g x) (digit r k g x) (digitUnits s) := by
  unfold oneDigit digitUnits
  refine (target_power g (primary hr hk)).bind ?_
  refine (target_power x (primary hr hk)).bind ?_
  refine (trial_spec _ _ _ (s := s)
    (fun i hi => (List.mem_range.mp hi).le.trans hr)).relax ?_
  rw [List.length_range]
  exact Nat.mul_le_mul_right _ hr

omit [Group G] in
theorem digit_lt {r : ℕ} (hr : 0 < r) (k : ℕ) (g x : H) : digit r k g x < r := by
  unfold digit
  cases he : (List.range r).find? (fun j => decide ((g ^ (r ^ k)) ^ j = x ^ (r ^ k))) with
  | none => exact hr
  | some j => exact List.mem_range.mp (List.mem_of_find?_eq_some he)

omit [Group G] in
theorem digitLog_lt {r : ℕ} (hr : 0 < r) (k : ℕ) (g x : H) : digitLog r k g x < r^k := by
  induction k generalizing g x with
  | zero => rw [digitLog,pow_zero]; decide
  | succ k ih =>
    rw [digitLog,pow_succ']
    let j := digit r k g x
    have hd : j < r := digit_lt hr k g x
    have hm := Nat.mul_le_mul_left r (ih (g^r) (x / g^j))
    rw [Nat.mul_succ] at hm
    exact (Nat.add_lt_add_right hd _).trans_le ((Nat.add_comm _ _).le.trans hm)

end GI.FiniteAlgebra.ScalarProgram
