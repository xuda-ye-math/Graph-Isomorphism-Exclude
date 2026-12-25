module

public import GIReduce.Bound.Window.Scale

@[expose] public section

/-!
# Direct faithful intersection from a full-window string solver

There is exactly one string call. The auxiliary reserve pays for
the square action, the restricted lift and the compression on the
original degree. All of these lengths are polynomial in the size
of the square. The string charge is kept separately.
-/

namespace GI.Faithful.Window

open GI.Tables

variable {d k c : ℕ} (L : Solver) (e : ℕ) (x : Input d)

def localWork := SmallWork.scan ((task x).size^12) e

def exponent (k c e : ℕ) :=
  max (externalExponent k c) (sizeExponent k * (12 * (19+e))) + 1

def apply (L : Solver) (e : ℕ) (x : Input d) : x.Reply × ℕ :=
  let z := L.run (task x)
  (restore x z.1,z.2 + localWork e x)

theorem correct (hc : L.Correct) : x.Good (apply L e x).1 :=
  restore_good x _ (hc _)

theorem priced (hp : L.Priced c) (hd : 5 ≤ d) (hs : x.degree ≤ ceiling d k) :
    (apply L e x).2 ≤ (Scales.mk d).W^exponent k c e := by
  have hw : 2 ≤ (Scales.mk d).W := Nat.le_self_pow (show d ≠ 0 by omega) _
  have hm := SmallWork.scan_bound ((task x).small.trans (Nat.le_self_pow (by decide : 12 ≠ 0) _)) e
  rw [← pow_mul] at hm
  have hb := hm.trans (Nat.pow_le_pow_left (size_power x hs hd) _)
  rw [← pow_mul] at hb
  exact Size.plus hw ((hp (task x)).trans (bound_power x hs hd c)) hb

def direct (d k : ℕ) : LargeDirect d k where
  run x _ := apply L e x

theorem direct_correct (hc : L.Correct) : (direct L e d k).Correct :=
  fun x _ => correct L e x hc

theorem direct_priced (hp : L.Priced c) (hd : 5 ≤ d) :
    (direct L e d k).Priced (exponent k c e) :=
  fun x h => priced L e x hp hd h.1.2.1

end GI.Faithful.Window
