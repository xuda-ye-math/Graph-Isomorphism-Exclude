module

public import GIReduce.Bound.Inflation.Walk

@[expose] public section

/-!
# Projection cost after eliminating all normal layers

The charge is based on actual visits and the actual cost of called
procedures. Each unit receives the common packet-operation reserve
and the cost of reading elementary coordinates. The large exponent
in the recognition bound is absent from the charge computation.
-/

namespace GI.Faithful.Inflated

open GI.Faithful.Layer GI.Tables GI.Bound

variable {d k N a b e r : ℕ} {t : TopQuestion d} (h : SmallIndex k N t)
    (he : t.J.cyclicLifts = []) (s : Access d k a b e)

def fee (t : TopQuestion d) (k a N e visits : ℕ) :=
  SmallWork.full (capacity d k a N) e visits * t.perCoordinate

def costExponent (k a b e r : ℕ) :=
  max (1+levelExponent k a b e r) 1 + 1 + 8*(19+e) + 1

def price (k a b e r : ℕ) : Monomial :=
  let u := capacityExponent k a * costExponent k a b e r
  ⟨u,26*u⟩

theorem fee_bound (hp : ∀ D h, (s.direct D h).Priced r) :
    fee t k a N e (outcome h he s).data.visits ≤ (capacity d k a N)^costExponent k a b e r := by
  have hn : 16 ≤ capacity d k a N := enough h.1
  have h₂ : 2 ≤ capacity d k a N := by omega
  have hm := SmallWork.scan_bound (hn.trans (Nat.le_self_pow (by decide : 8 ≠ 0) _)) e
  rw [← pow_mul] at hm
  have hz := Size.plus h₂ (outcome_price h he s hp) (Size.one (by omega : 1 ≤ capacity d k a N))
  exact Size.mul (Size.mul hz hm) (Size.one ((t.coordinate_allowance h.1).trans (base_le _ _ _ _)))

theorem total_price (hp : ∀ D h, (s.direct D h).Priced r) :
    fee t k a N e (outcome h he s).data.visits ≤ (price k a b e r).eval (Scales.mk d).F N := by
  have hN := (by decide : 2 ≤ 16).trans (t.min_measure.trans h.1)
  apply (fee_bound h he s hp).trans
  apply (Nat.pow_le_pow_left (capacity_bound s.hd hN) _).trans
  rw [← pow_mul,allowance,projectedCap,mul_pow,← pow_mul]
  exact le_rfl

def answer : t.Reply × ℕ :=
  let z := outcome h he s
  (t.finishPairs z.data,fee t k a N e z.data.visits)

theorem solution (hp : ∀ D h, (s.direct D h).Priced r) :
    t.Good (answer h he s).1 ∧ (answer h he s).2 ≤ (price k a b e r).eval (Scales.mk d).F N :=
  ⟨full_answer h he s,total_price h he s hp⟩

def projection (s : Access d k a b e) : OrdinaryProjection d k where
  run _ _ h he := answer h.1.1.1 he s

theorem projection_correct : (projection s).Correct :=
  fun _ _ h he => full_answer h.1.1.1 he s

theorem projection_priced (hp : ∀ D h, (s.direct D h).Priced r) :
    (projection s).Priced (price k a b e r) :=
  fun _ _ h he => total_price h.1.1.1 he s hp

end GI.Faithful.Inflated
