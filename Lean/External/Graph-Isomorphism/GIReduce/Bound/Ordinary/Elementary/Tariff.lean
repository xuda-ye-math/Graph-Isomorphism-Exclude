module

public import GIReduce.Bound.Ordinary.Elementary.Dispatch

@[expose] public section

/-!
# Uniform price of the classified step

Charging all classification and pullback stages increases the local
exponent by at most one. The bound counts every request on the actual
trace, including those whose replies are incorrect.
-/

namespace GI.Faithful.Ordinary.Elementary.Dispatch

open GI.Faithful.Layer GI.Faithful.Inflated GI.Bound GI.Tables
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k b : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (F : Frame j) (he : F.Exact) (hb : j.cover.denominator ≤ B.group)
    (A : AffineSolver d k) (ha : A.Priced b) (z : (j.single hd).Pairs)
    (f : Service F B U k)

def price (b : ℕ) := Perfect.raise ⟨1,13⟩ (workExponent b + 1)

theorem local_bound :
    (dispatch F he hb A ha z).localCost f ≤ scanAllowance j hd ^ (workExponent b + 1) := by
  rw [dispatch,Query.localCost_substitute]
  have hs := (j.single hd).min_measure
  have hx : (j.single hd).measure ≤ scanAllowance j hd :=
    Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos
  have h₂ : 2 ≤ scanAllowance j hd := by omega
  have ht := (work hb A ha z (answers F he f)).trans (budget_bound hs)
  have hn := (Elementary.calls hb A ha z (answers F he f)).trans (Nat.pow_le_pow_left hx _)
  have hg := Query.map_sum_le ((step hb A ha z).requests (answers F he f))
    (fun q => (q.route F he).localCost f) (scanAllowance j hd ^ 31)
    (fun q _ => (q.route_cost F he f).le.trans (q.fee_bound F))
  have hc := hg.trans (Size.mul hn (le_refl _))
  exact Size.add h₂ ht (Size.up h₂ hc (by unfold workExponent rateExponent; omega))

theorem priced : (dispatch F he hb A ha z).localCost f ≤
    (price b).eval (Scales.mk d).F j.measure := by
  rw [price,Perfect.raise_eval,Monomial.eval,pow_one]
  exact (local_bound F he hb A ha z f).trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (j.single_size hd)) _)

end GI.Faithful.Ordinary.Elementary.Dispatch
