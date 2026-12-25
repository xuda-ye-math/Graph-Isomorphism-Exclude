module

public import GIReduce.Bound.Layers.Dimensions

@[expose] public section

/-!
# A single work price for the affordable layers

The ledger includes each normal search node, its atom search reserve,
the order computations, the terminal elementary tests, lifting and
projection, and the actual visit counts on the paired cosets.
-/

namespace GI.Faithful.Layer

open GI.Tables GI.Bound

variable {d k N e : ℕ} (t : TopQuestion d) (h : t.measure ≤ N)

include h in
theorem search_count (R : t.Route (allowance d N)) :
    R.levels ≤ allowance d N ∧ R.probes ≤ allowance d N := by
  have hd := t.degree_le
  have hn := t.min_measure
  have h₂ : 2 ≤ t.measure := by omega
  have hm := Nat.pow_le_pow_left (by omega : t.J.degree ≤ t.measure) 2
  have hu := Size.plus h₂ hm (Size.one (by omega : 1 ≤ t.measure))
  exact ⟨R.levels_bound.trans ((Size.up h₂ hu (by decide)).trans (base t h)),
    R.probes_bound.trans ((Size.up h₂ (Size.mul hu hm) (by decide)).trans (base t h))⟩

def searchWork (N : ℕ) :=
  (t.route N).probes * (Fixed.AtomSearch.units t.J.degree + 1) + (t.route N).levels

include h in
theorem search_price : searchWork t N ≤ (allowance d N)^5 := by
  have hn := min t h
  have h₂ : 2 ≤ allowance d N := by omega
  obtain ⟨hl,hp⟩ := search_count t h (t.route N)
  exact Size.plus h₂ (Size.mul (Size.one hp)
    (Size.plus h₂ (atom_units t h) (Size.one (by omega : 1 ≤ allowance d N)))) (Size.one hl)

variable {r : (t.reduced N).Reply} (hr : (t.reduced N).Exact r)

def rounds := searchWork t N +
  ((t.reduced N).terminalVisits (N^26) + (t.unwind (t.route N) hr).data.visits) + 4

theorem round_count (hb : BeyondPowers k N t) (he : t.J.cyclicLifts = []) :
    rounds t hr ≤ ((allowance d N)^2)^6 := by
  have hh := hb.1.1.1.1
  have hn := min t hh
  have h₂ : 2 ≤ allowance d N := by omega
  have hl := (search_count t hh (t.route N)).1
  have ht := (t.reduced N).terminalVisits_bound (t.reduced_small hb he).1
  have hv := t.unwind_visits (t.route N) hr
  rw [Nat.mul_comm 6 t.q,pow_mul] at hv
  have hu := hv.trans (Size.mul (Size.one hl) (Nat.pow_le_pow_left (stages_count t hh) 6))
  rw [← pow_mul]
  exact Size.up h₂ (Size.plus h₂ (Size.plus h₂ (search_price t hh) (Size.plus h₂ ht hu))
    (Size.one (by omega : 4 ≤ allowance d N))) (by decide)

def charge (e : ℕ) : Monomial := ⟨2*SmallWork.exponent e,26*(2*SmallWork.exponent e)⟩

def fee (e : ℕ) := SmallWork.full ((allowance d N)^2) e (rounds t hr)

theorem priced (hb : BeyondPowers k N t) (he : t.J.cyclicLifts = []) :
    fee t hr e ≤ (charge e).eval (Scales.mk d).F N := by
  have hn := min t hb.1.1.1.1
  apply le_trans (SmallWork.full_bound (hn.trans (Nat.le_self_pow (by decide) _))
    e (round_count t hr hb he))
  rw [← pow_mul,allowance,projectedCap,mul_pow,← pow_mul]
  exact le_rfl

end GI.Faithful.Layer
