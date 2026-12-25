module

public import GIReduce.Bound.Quartic.Inflation.Walk

@[expose] public section

/-!
# Ordinary small-index projection at the quartic price

Only the bounded affine solver remains a parameter. The direct
diagonal calculation, the normal walk, and all restoration charges
are included. The degree bound is needed only for the price.
-/

namespace GI.Quartic.Inflation

open GI.Faithful GI.Faithful.Layer GI.Tables GI.Simple

variable {d k N b : ℕ} {t : TopQuestion d}

open GI.Faithful.Inflated (AffineSolver)
open GI.Bound (Monomial)

def fee (t : TopQuestion d) (k N e visits : ℕ) :=
  SmallWork.full (capacity d k N) e visits * t.perCoordinate

def costExponent (k b e : ℕ) :=
  max (1+levelExponent k b e) 1 + 1 + 8*(19+e) + 1

def price (k b e : ℕ) : Monomial :=
  let u := (k+5) * costExponent k b e
  ⟨u,26*u⟩

variable (h : SmallIndex k N t) (he : t.J.cyclicLifts = [])
    (A : AffineSolver d k) (ha : A.Priced b) (e : ℕ)

theorem fee_bound (hd : 5 ≤ d) :
    fee t k N e (outcome h he A ha e).data.visits ≤
      (capacity d k N)^costExponent k b e := by
  have hn : 16 ≤ capacity d k N := enough k (t.min_measure.trans h.1)
  have h₂ : 2 ≤ capacity d k N := by omega
  have hm := SmallWork.scan_bound (hn.trans (Nat.le_self_pow (by decide : 8 ≠ 0) _)) e
  rw [← pow_mul] at hm
  have hz := Size.plus h₂ (outcome_price h he A ha e hd)
    (Size.one (by omega : 1 ≤ capacity d k N))
  have hs := (t.coordinate_allowance h.1).trans (ordinary_le hd k N)
  exact Size.mul (Size.mul hz hm) (Size.one hs)

theorem total_price (hd : 5 ≤ d) :
    fee t k N e (outcome h he A ha e).data.visits ≤ (price k b e).eval (workScale d) N := by
  apply (fee_bound h he A ha e hd).trans
  rw [capacity,← pow_mul,base,mul_pow,← pow_mul]
  exact le_rfl

def answer : t.Reply × ℕ :=
  let z := outcome h he A ha e
  (t.finishPairs z.data,fee t k N e z.data.visits)

theorem solution (hd : 5 ≤ d) :
    t.Good (answer h he A ha e).1 ∧
      (answer h he A ha e).2 ≤ (price k b e).eval (workScale d) N :=
  ⟨full_answer h he A ha e,total_price h he A ha e hd⟩

def projection : OrdinaryProjection d k where
  run _ _ h he := answer h.1.1.1 he A ha e

theorem projection_correct : (projection A ha e).Correct :=
  fun _ _ h he => full_answer h.1.1.1 he A ha e

theorem projection_priced (hd : 5 ≤ d) :
    OrdinaryPriced (projection A ha e) (price k b e) :=
  fun _ _ h he => total_price h.1.1.1 he A ha e hd

end GI.Quartic.Inflation
