module

public import GITheory.Group.Height.Cap

@[expose] public section

/-!
# Allowances for a large normal layer

If a simple power has many coordinates, its index pays the whole
factor price. Otherwise the positions and the solvable outer part can
be paid from the allowance alone.
-/

namespace GI.Height.slack

open GI.CFSG

variable {m n k r x e : ℕ}

theorem mono (h : m ≤ n) : slack m ≤ slack n :=
  Nat.add_le_add_left (Nat.div_le_div_right (cap.mono h)) _

theorem large_product (hn : 2^64 ≤ n) (h : n ≤ 5*k^2) : 2^20*n ≤ k*cap n := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow,mul_pow]
  have hl := cap.lower_square hn
  have hp := Nat.mul_le_mul h hl
  rw [mul_left_comm n,← pow_two,mul_assoc 5] at hp
  omega

theorem quotient (hn : 2^64 ≤ n) (he : n = m+k) (h : n ≤ 5*k^2) :
    slack m + 2 ≤ slack n := by
  have hg := cap.gap (a := 4) (by omega) he (by
    have := large_product hn h
    omega)
  unfold slack
  omega

theorem wide (hn : 2^64 ≤ n) (he : n = m+k) (hr : n ≤ r^2)
    (hx : 0 < x) (hk : r*x ≤ k) :
    slack m + multiplier * cap x + 1 ≤ slack n := by
  have hp := large_product hn (show n ≤ 5*r^2 by omega)
  have hu : 3*n*(2^17*cap x+2) ≤ k*cap n := by
    calc
      _ ≤ 3*n*(131074*x) := Nat.mul_le_mul_left _ (by have := cap.le x; omega)
      _ = 393222*n*x := by ring
      _ ≤ r*cap n*x := Nat.mul_le_mul_right _ (by omega)
      _ = r*x*cap n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hk
  have hg := cap.gap (by omega) he hu
  unfold slack multiplier
  omega

theorem narrow (hn : 2^64 ≤ n) (hr : r^2 ≤ n) (he : e^2 ≤ 256*n) :
    256*multiplier*r + e + 1 ≤ slack n := by
  have := Scale.floor_ge
  have hs := cap.lower_square hn
  have hr' : 2^31*r ≤ cap n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow,← pow_mul]
    exact (Nat.mul_le_mul_left _ hr).trans hs
  have he' : 2^27*e ≤ cap n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow,← pow_mul]
    exact (Nat.mul_le_mul_left _ he).trans (by rw [← mul_assoc]; exact hs)
  unfold slack multiplier
  omega

theorem tiny (h : n ≤ Scale.floor) : multiplier*n ≤ slack n :=
  (Nat.mul_le_mul_left _ h).trans (Nat.le_add_right _ _)

theorem proper (ht : cutoff ≤ n) (hm : m ≤ 2*n) (hx : 16*x ≤ 15*n) :
    multiplier * cap x + slack m + 1 ≤ multiplier * cap n := by
  have hn := cap.above ht
  have hf := cap.fraction hx
  have hd := cap.twice hm
  have := floor_cutoff.trans hn
  have := Scale.floor_ge
  unfold slack multiplier
  omega

theorem alternating (ht : cutoff ≤ n) (hm : m ≤ 2*n) (hx : x ≤ n)
    (he : e^2 ≤ 2^760*Scale.fourth*x) :
    multiplier*e + slack m + 1 ≤ multiplier*cap n := by
  have hn := cap.above ht
  have hf : 2*e ≤ cap n := by
    apply cap.le_iff.mpr
    have hh : (2*e)^2 ≤ 2^762*Scale.fourth*n := by
      rw [mul_pow]
      apply (Nat.mul_le_mul_left _ (he.trans (Nat.mul_le_mul_left _ hx))).trans
      rw [← mul_assoc, ← mul_assoc, ← pow_add]
    have hu : 2^762 * Scale.fourth ≤ n := by unfold cutoff at ht; omega
    have hv : 2^762 * Scale.fourth ≤ slopeSq := by unfold slopeSq; omega
    exact ⟨(Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      (hh.trans (by rw [pow_two]; exact Nat.mul_le_mul_right _ hu)),
      hh.trans (Nat.mul_le_mul_right _ hv)⟩
  have hd := cap.twice hm
  have := floor_cutoff.trans hn
  have := Scale.floor_ge
  unfold slack multiplier
  omega

end GI.Height.slack


