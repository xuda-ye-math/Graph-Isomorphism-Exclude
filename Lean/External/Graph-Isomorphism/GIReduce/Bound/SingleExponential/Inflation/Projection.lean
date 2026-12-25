module

public import GIReduce.Bound.SingleExponential.Inflation.Visits

@[expose] public section

/-!
# Projection with a single-exponential normal walk

Run the normal walk on the quotient with its cyclic part removed.
The final sweep restores the original constraints. Every local charge
includes the capacity used by the physical program. The additional
terms count the actual visits in the walk and in the return sweep.
-/

noncomputable section
namespace GI.SingleExponential.Inflation

open GI.Faithful GI.Faithful.Layer GI.Tables GI.Bound
open GI.Faithful.Inflated (AffineSolver)

variable {d k N : ℕ} {t : TopQuestion d} (main : GI.CFSG.Factors) (hd : 5 ≤ d)
    (h : SmallIndex k N t) (he : t.J.cyclicLifts = []) (A : AffineSolver d k) (e : ℕ)

def ordinary : t.Reply × ℕ :=
  let z := outcome main hd h he A e
  (t.finishPairs z.data, capacity d k N + z.data.visits)

theorem ordinary_good : t.Good (ordinary main hd h he A e).1 :=
  full_answer main hd h he A e

theorem ordinary_lower : capacity d k N ≤ (ordinary main hd h he A e).2 :=
  Nat.le_add_right _ _

def ordinaryPower (k e : ℕ) := max 1 (1 + stepExponent k e) + 1

theorem ordinary_price :
    (ordinary main hd h he A e).2 ≤ (capacity d k N) ^ ordinaryPower k e :=
  Size.plus ((by decide : 2 ≤ 16).trans (enough k (t.min_measure.trans h.1)))
    (Size.one le_rfl) (outcome_price main hd h he A e)

def sweepFee {r : t.plain.Reply} (hr : t.plain.Exact r) :=
  t.rounds (t.matched hr).finalPairs.visits + 1

include h in
theorem sweep_price {r : t.plain.Reply} (hr : t.plain.Exact r) :
    sweepFee hr ≤ (capacity d k (N ^ 13)) ^ 9 := by
  let C := capacity d k (N ^ 13)
  have hv : 16 ≤ N ^ 13 := (t.min_measure.trans h.1).trans (Nat.le_self_pow (by decide) _)
  have hN : 16 ≤ C := enough _ hv
  have h₂ : 2 ≤ C := by omega
  have hl := t.degree_le
  have ht : t.J.degree + 1 ≤ C := (show t.J.degree + 1 ≤ N by have := h.1; omega).trans
    ((Nat.le_self_pow (by decide : 13 ≠ 0) _).trans (size_le _ _ _))
  have hq := (t.matched hr).sweep_visits (t.J.degree + 1)
  rw [show (t.matched hr).data.visits = 0 from rfl, Nat.zero_add,
    Nat.mul_comm 6 d, pow_mul] at hq
  have hf := hq.trans (Size.mul (Size.one ht) (Nat.pow_le_pow_left (parameter_le k hv) 6))
  exact Size.plus h₂ (Size.plus h₂ hf (Size.one ht)) (Size.one (by omega : 1 ≤ C))

def complete : t.Reply × ℕ :=
  let z := ordinary main hd (t.plain_small h) t.plain_empty A e
  let hr := (ordinary_good main hd (t.plain_small h) t.plain_empty A e).1
  ((t.matched hr).finish, z.2 + sweepFee hr)

def projection : Projection d k where
  run _ _ h := complete main hd h.1 A e

theorem projection_correct : (projection main hd A e).Correct :=
  fun _ x w => x.after_plain (ordinary_good main hd (x.plain_small w.1) x.plain_empty A e).1

def fullPower (k e : ℕ) := max (ordinaryPower k e) 9 + 1

def price (k e : ℕ) : Monomial :=
  let u := (k + 5) * fullPower k e
  ⟨u, (13 * 26) * u⟩

theorem complete_price : (complete main hd h A e).2 ≤ (price k e).eval (workScale d) N := by
  have hv : 16 ≤ N ^ 13 := (t.min_measure.trans h.1).trans (Nat.le_self_pow (by decide) _)
  have h₂ : 2 ≤ capacity d k (N ^ 13) := (by decide : 2 ≤ 16).trans (enough _ hv)
  apply le_trans (Size.plus h₂ (ordinary_price main hd (t.plain_small h) t.plain_empty A e)
    (sweep_price h (ordinary_good main hd (t.plain_small h) t.plain_empty A e).1))
  rw [capacity, base, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul, ← Nat.mul_assoc 13 26]
  exact le_rfl

theorem projection_priced : ProjectionPriced (projection main hd A e) (price k e) :=
  fun _ _ w => complete_price main hd w.1 A e

end GI.SingleExponential.Inflation
