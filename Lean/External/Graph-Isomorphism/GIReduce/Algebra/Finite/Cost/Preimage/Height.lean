module

public import GIReduce.Algebra.Finite.Cost.Preimage.Power

@[expose] public section

/-!
# Measuring the primary order of a generator image

Compute its complementary power once, then test prime powers in
descending order. At most s² powers are tested for each prime.
-/

namespace GI.FiniteAlgebra.ScalarProgram

open Transport

variable {G H : Type*} [Group G] [Group H] [DecidableEq H]

def seek (r : ℕ) (x : H) : ℕ → Plan G H ℕ
  | 0 => .done 0
  | k+1 =>
    (tpow x (r^k)).bind fun y =>
    (equal y 1).bind fun b =>
      if b then seek r x k else .done (k+1)

theorem seek_spec (x : H) {r s k : ℕ} (hr : r ≤ s) (hk : k ≤ s*s) :
    Computes (G := G) (seek r x k)
      (Nat.findGreatest (fun i => i = 0 ∨ x ^ (r ^ (i-1)) ≠ 1) k) (k*(powUnits s+1)) := by
  induction k with
  | zero => exact (Computes.done _).relax (Nat.zero_le _)
  | succ k ih =>
    have hl := (Nat.le_succ k).trans hk
    rw [seek,Nat.findGreatest_succ,Nat.succ_mul,add_comm (k*(powUnits s+1)),add_assoc]
    refine (target_power x (primary hr hl)).bind ?_
    refine (Computes.equal _ _).bind ?_
    by_cases h : x ^ (r^k) = 1
    · simpa [h] using ih hl
    · simp [h]
      exact (Computes.done _).relax (Nat.zero_le _)

def score (s r : ℕ) (x : H) : Plan G H ℕ :=
  (tpow x (complementAt r s.factorial)).bind fun y =>
    seek r y (Nat.log 2 s.factorial)

def scoreUnits (s : ℕ) := powUnits s + s*s*(powUnits s+1)

theorem complement_small (r s : ℕ) :
    complementAt r s.factorial < 2^bits s := divisor (Nat.div_le_self _ _)

theorem score_spec (x : H) {s r : ℕ} (hr : r ≤ s) :
    Computes (G := G) (score s r x) (height r s.factorial x) (scoreUnits s) := by
  unfold score scoreUnits
  refine (target_power x (complement_small r s)).bind ?_
  have hk : Nat.log 2 s.factorial ≤ s*s := log_bound (dvd_refl _)
  exact (seek_spec _ hr hk).relax (Nat.mul_le_mul_right _ hk)

end GI.FiniteAlgebra.ScalarProgram
