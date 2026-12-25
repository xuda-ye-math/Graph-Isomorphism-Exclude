module

public import GIReduce.Bound.LogSquared.Wide.Lift

@[expose] public section

/-!
# The one-row return ledger

Charge for probes even on a failed scan. The return pays separately
for every visit on the actual trace. The list cap is applied only
once, with the original size as its argument.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide.Stair
open GI.Faithful GI.Bound GI.Faithful.Ordinary GI.Faithful.Layer
variable {d w p e : ℕ} {j : Internal d} {c : Rules} (F : Frame j) (hd : 5 ≤ d)

open GI.LogSquaredBudget (sum product power)
variable {v : ℕ}

def units (hd : 5 ≤ d) (v : ℕ) :=
  1 + (route F hd).probes + (route F hd).levels + v

def fee (hd : 5 ≤ d) (e v : ℕ) := units F hd v * (cap j hd + j.measure)^e

private theorem tally {n r a b : ℕ} (h : r ≤ LogSquaredBudget 0 1 n d)
    (hl : a ≤ r^2+1) (hp : b ≤ (r^2+1)*r^2) (hv : v ≤ a*64) :
    1+b+a+v ≤ LogSquaredBudget 0 78 n d := by
  have ho : 1 ≤ LogSquaredBudget 0 0 n d := LogSquaredBudget.positive _ _ _ _
  have hs := power h 2
  have l := hl.trans (sum hs ho)
  have z := hp.trans (product (sum hs ho) hs)
  have res := sum (sum (sum ho z) l) (hv.trans (product l (LogSquaredBudget.constant 64 n d)))
  norm_num only [Nat.add_zero,Nat.zero_add,Nat.zero_mul,one_mul] at res
  exact res

theorem counts (hv : v ≤ (route F hd).levels * 2^(6*(j.single hd).q)) :
    units F hd v ≤ LogSquaredBudget 0 78 j.measure d := by
  have h : j.degree ≤ LogSquaredBudget 0 1 j.measure d := by
    have := j.header.1
    simp [LogSquaredBudget]
    omega
  exact tally h (route F hd).levels_bound (route F hd).probes_bound hv

private theorem cap_mul {n x : ℕ} (hs : scale d ≤ LogSquaredBudget 1 0 n d)
    (ht : x ≤ LogSquaredBudget 0 13 n d) :
    scale d * x^26 ≤ LogSquaredBudget 1 (13*26) n d := by
  simpa only [Nat.zero_mul,Nat.add_zero,Nat.zero_add] using product hs (power ht 26)

theorem cap_bound : cap j hd ≤ LogSquaredBudget 1 (13*26) j.measure d := by
  have hs : scale d ≤ LogSquaredBudget 1 0 j.measure d := by
    rw [LogSquaredBudget.scale,pow_one,pow_zero,mul_one]
  have ht := (j.single_size hd).trans
    ((Nat.pow_le_pow_left (Nat.le_add_right _ 2) _).trans (Exact.ordinary j.measure d 13))
  exact cap_mul hs ht

def price (e : ℕ) := 78 + (13*26+1+1)*e

theorem bound (e : ℕ) (hv : v ≤ (route F hd).levels * 2^(6*(j.single hd).q)) :
    fee F hd e v ≤ LogSquaredBudget e (price e) j.measure d := by
  have hn : j.measure ≤ LogSquaredBudget 0 1 j.measure d := by simp [LogSquaredBudget]
  simpa only [fee,price,Nat.add_zero,Nat.zero_add,one_mul] using
    product (counts F hd hv) (power (sum (cap_bound (j := j) hd) hn) e)

end GI.LogSquared.Wide.Stair
