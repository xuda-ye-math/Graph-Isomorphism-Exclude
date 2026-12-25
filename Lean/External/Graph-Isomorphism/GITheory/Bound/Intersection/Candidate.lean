module

public import GITheory.Bound.Intersection.Descent
public import GITheory.Bound.Cost.Scale
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# I4. Candidates above the recursive threshold

Squaring the candidate estimate avoids a rounded square root. If the recursive
test fails, the logarithm of the parent degree and then the candidate degree
are bounded in terms of the degree parameter alone.
-/

namespace GI.Faithful

/-- The logarithm in the candidate estimate is rounded up. -/
def logSize (s : ℕ) : ℕ := Nat.clog 2 (s + 2)

/-- Squared form of `v ≤ √s · P^a · (1 + log₂(s+2))^b`. -/
def Candidate (sc : Scales) (a b s v : ℕ) : Prop :=
  v ^ 2 ≤ s * (sc.P ^ a * (logSize s + 1) ^ b) ^ 2

/-- These exponents are used only in the proof. The guard never reads them. -/
def fallbackLog (a b : ℕ) : ℕ := (2 + a * 4) * 2 + (b * 4 * 2) ^ 2

def fallbackPower (a b : ℕ) : ℕ :=
  fallbackLog a b + (a + fallbackLog a b * b) * 2

variable {sc : Scales} {a b s v : ℕ}

theorem failed_test (hc : Candidate sc a b s v) (hf : s ^ 3 < v ^ 4) :
    s < (sc.P ^ a * (logSize s + 1) ^ b) ^ 4 := by
  apply Nat.lt_of_mul_lt_mul_left (a := s ^ 2)
  calc
    s ^ 2 * s = s ^ 3 := (Nat.pow_succ _ _).symm
    _ < v ^ 4 := hf
    _ = (v ^ 2) ^ 2 := Nat.pow_mul v 2 2
    _ ≤ (s * (sc.P ^ a * (logSize s + 1) ^ b) ^ 2) ^ 2 :=
      Nat.pow_le_pow_left hc _
    _ = _ := by rw [Nat.mul_pow, ← Nat.pow_mul]

theorem direct_log_bound (hc : Candidate sc a b s v) (h : route sc.P s v = .direct) :
    logSize s ≤ sc.r ^ 2 * fallbackLog a b := by
  obtain ⟨hs, _, hf⟩ := direct_iff.mp h
  have hlog : 2 ^ logSize s ≤
      2 ^ (2 + sc.r ^ 2 * a * 4) * (logSize s + 1) ^ (b * 4) := by
    calc
      _ ≤ 2 * (s + 2) := Binary.pow_clog_le (by omega)
      _ ≤ 2 ^ 2 * s := by omega
      _ ≤ 2 ^ 2 * (sc.P ^ a * (logSize s + 1) ^ b) ^ 4 :=
        Nat.mul_le_mul_left _ (failed_test hc hf).le
      _ = _ := by
        unfold Scales.P
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.mul_assoc,
          ← Nat.pow_add, ← Nat.mul_assoc]
  have hr : 1 ≤ sc.r ^ 2 := Nat.one_le_pow _ _ sc.r_pos
  calc
    _ ≤ (2 + sc.r ^ 2 * a * 4) * 2 + (b * 4 * 2) ^ 2 := Binary.absorb hlog
    _ ≤ sc.r ^ 2 * 2 * 2 + sc.r ^ 2 * a * 4 * 2 + sc.r ^ 2 * (b * 4 * 2) ^ 2 := by
      have hcoef := Nat.mul_le_mul_right ((b * 4 * 2) ^ 2) hr
      rw [Nat.one_mul] at hcoef
      omega
    _ = _ := by unfold fallbackLog; ring

theorem direct_degree_bound (hc : Candidate sc a b s v) (h : route sc.P s v = .direct) :
    v ≤ sc.P ^ fallbackPower a b := by
  have hx : 2 ^ logSize s ≤ sc.P ^ fallbackLog a b := by
    rw [Scales.P, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (direct_log_bound hc h)
  have hs : s ≤ sc.P ^ fallbackLog a b :=
    le_trans (Nat.le_add_right s 2) (le_trans (Nat.le_pow_clog (by decide) _) hx)
  have hlog := le_trans (Binary.succ_le_pow (logSize s)) hx
  calc
    _ ≤ v ^ 2 := Nat.le_self_pow (by decide) _
    _ ≤ s * (sc.P ^ a * (logSize s + 1) ^ b) ^ 2 := hc
    _ ≤ sc.P ^ fallbackLog a b *
        (sc.P ^ a * (sc.P ^ fallbackLog a b) ^ b) ^ 2 :=
      Nat.mul_le_mul hs (Nat.pow_le_pow_left
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog _)) _)
    _ = _ := by
      unfold fallbackPower
      rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_mul, ← Nat.pow_add]

/-- All non-recursive branches either finish trivially or call a small-domain
routine at a degree bounded by a fixed power of the parameter scale. -/
theorem route_spec (hc : Candidate sc a b s v) :
    match route sc.P s v with
    | .trivial => s ≤ 1
    | .small => s + 2 ≤ sc.P
    | .recurse => v < s ∧ v ^ 4 ≤ s ^ 3
    | .direct => v ≤ sc.P ^ fallbackPower a b := by
  cases h : route sc.P s v with
  | trivial => exact trivial_iff.mp h
  | small => exact (small_iff.mp h).2
  | recurse => exact ⟨recursive_lt h, (recurse_iff.mp h).2.2⟩
  | direct => exact direct_degree_bound hc h

end GI.Faithful
