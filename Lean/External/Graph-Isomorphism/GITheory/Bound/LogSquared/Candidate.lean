module

public import GITheory.Bound.Intersection.TwoPass
public import GITheory.Bound.LogSquared.Domain

@[expose] public section

/-!
# Rejected candidates have polynomial degree

Only the actual degree parameter enters the candidate estimate. The much
larger allowance for local work is never used as a threshold or a degree.
-/

namespace GI.LogSquared
open GI.Faithful

def Candidate (d a b s v : ℕ) : Prop :=
  v^2 ≤ s * ((d+2)^a * (logSize s+1)^b)^2

variable {d a b s v : ℕ}

theorem Candidate.parent (h : Candidate d a b s v) (hs : 1 < s) (hf : s^3 < v^4) :
    logSize s ≤ logSize d * fallbackLog a b := by
  have raw : s < ((d+2)^a * (logSize s+1)^b)^4 := by
    apply Nat.lt_of_mul_lt_mul_left (a := s^2)
    rw [← pow_succ]
    refine hf.trans_le ?_
    rw [show 4 = 2*2 from rfl,pow_mul v]
    exact (Nat.pow_le_pow_left h 2).trans (by rw [mul_pow,← pow_mul])
  have hg : d+2 ≤ 2^logSize d := Nat.le_pow_clog (by decide) _
  have bound : 2^logSize s ≤ 2^(2+logSize d*a*4) * (logSize s+1)^(b*4) := by
    calc
      _ ≤ 2*(s+2) := Binary.pow_clog_le (by omega)
      _ ≤ 2^2*s := by omega
      _ ≤ 2^2*((2^logSize d)^a*(logSize s+1)^b)^4 := by
        exact Nat.mul_le_mul_left _ (raw.le.trans (Nat.pow_le_pow_left
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hg _)) _))
      _ = _ := by rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,pow_add, mul_assoc, mul_assoc (logSize d)]
  refine (Binary.absorb bound).trans ?_
  have hpos : 1 ≤ logSize d := Nat.clog_pos (by decide) (by omega)
  have hmul := Nat.mul_le_mul_right ((b*4*2)^2) hpos
  rw [one_mul] at hmul
  unfold fallbackLog
  rw [mul_add (logSize d),← mul_assoc,mul_add (logSize d),← mul_assoc]
  omega

theorem Candidate.fallback (h : Candidate d a b s v) (hs : 1 < s) (hf : s^3 < v^4) :
    v ≤ (d+2)^(2*fallbackPower a b) := by
  let P := 2^logSize d
  have hd : d+2 ≤ P := Nat.le_pow_clog (by decide) _
  have hp : P ≤ (d+2)^2 := (Binary.pow_clog_le (by omega : 1 < d+2)).trans
    (by rw [sq]; exact Nat.mul_le_mul_right _ (by omega))
  have hx : 2^logSize s ≤ P^fallbackLog a b := by
    rw [show P = 2^logSize d from rfl,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (h.parent hs hf)
  have hn := (Nat.le_add_right s 2).trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans hx)
  have hl := (Binary.succ_le_pow (logSize s)).trans hx
  rw [pow_mul]
  refine le_trans ?_ (Nat.pow_le_pow_left hp _)
  refine (Nat.le_self_pow (by decide : 2 ≠ 0) v).trans (h.trans ?_)
  refine (Nat.mul_le_mul hn (Nat.pow_le_pow_left
    (Nat.mul_le_mul (Nat.pow_le_pow_left hd a) (Nat.pow_le_pow_left hl b)) 2)).trans ?_
  rw [← pow_mul P (fallbackLog a b) b,← pow_add,← pow_mul P _ 2,← pow_add]
  exact le_rfl

theorem Candidate.rejected (h : Candidate d a b s v) (hd : 1 < d) (hs : d < s)
    (ht : ¬ v^4 ≤ s^3) : v ≤ (d+2)^(2*fallbackPower a b+1) :=
  (h.fallback (hd.trans hs) (Nat.lt_of_not_ge ht)).trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))

end GI.LogSquared
