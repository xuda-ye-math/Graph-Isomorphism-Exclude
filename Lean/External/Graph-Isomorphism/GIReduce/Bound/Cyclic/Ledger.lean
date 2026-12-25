module

public import GIReduce.Bound.Cyclic.Packet

@[expose] public section

/-!
# Dimensions and price of the sweep after an ordinary answer

For B = F N a full local node uses the search reserve at (B^8)^8.
This accommodates the two restricted kernels, every adjusted pair,
the domains of affine transformations and all subsequent compressed
lists. The visit count includes an extra setup for the initial lift.
-/

namespace GI.Faithful

open GI.Bound GI.Tables

variable {d N j e : ℕ}

namespace TopQuestion

variable (t : TopQuestion d) (h : t.measure ≤ N)
    {r : t.plain.Reply}

include h

theorem affine_cap (ha : 0 < j) (hb : j ≤ t.J.degree + 1) :
    (t.affineDomain j ha).points.length ≤ (projectedCap d N)^4 := by
  have hh := t.size_cap h
  have hn := t.min_measure.trans hh
  have he := t.points_bound.trans (Nat.pow_le_pow_left hh 2)
  have hq := t.degree_le.trans hh
  have hj := Size.one (hb.trans (t.count_cap h))
  apply (t.affineDomain_length _ _).trans
  exact Size.add (by omega) (Size.add (by omega) he he) (Size.mul
    (Size.one (by omega : t.q ≤ projectedCap d N)) (Size.mul hj hj))

theorem sweep_list (hr : t.plain.Good r) (n : ℕ) (b : GeneratorCoset (t.Source × t.Source))
    (hb : ((t.matched hr.1).sweep n).data.answer = some b) :
    b.generators.length ≤ ((projectedCap d N)^8)^8 := by
  have hh := t.size_cap h
  have hn := t.min_measure.trans hh
  rw [← pow_mul]
  cases n with
  | zero =>
    exact Size.up (by omega) ((t.recover_length hr hb).trans
      (Nat.pow_le_pow_left hh _)) (by decide)
  | succ n =>
    have he := t.points_bound.trans (Nat.pow_le_pow_left hh 2)
    apply ((t.matched hr.1).sweep_length n b hb).trans
    have h₄ := Size.mul (Size.one (show 4 ≤ projectedCap d N by omega)) he
    rw [sq]
    exact Size.up (by omega) (Size.mul h₄ h₄) (by decide)

theorem sweep_count (hr : t.plain.Exact r) :
    t.rounds (t.matched hr).finalPairs.visits + 1 ≤ ((projectedCap d N)^8)^6 := by
  have hn := t.min_measure
  have hm := hn.trans (t.size_cap h)
  have he : 2^d ≤ projectedCap d N :=
    (Scales.mk d).W_le_F.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hv := (t.matched hr).sweep_visits (t.J.degree + 1)
  rw [show (t.matched hr).data.visits = 0 from rfl,Nat.zero_add,
    Nat.mul_comm 6 d,pow_mul] at hv
  have hf := hv.trans (Size.mul (Size.one (t.count_cap h)) (Nat.pow_le_pow_left he 6))
  rw [← pow_mul]
  exact Size.up (by omega) (Size.plus (by omega) (Size.plus (by omega) hf
    (Size.one (t.count_cap h))) (Size.one (by omega : 1 ≤ projectedCap d N))) (by decide)

end TopQuestion

namespace AffineWork

def charge (e : ℕ) := Monomial.mk (8 * SmallWork.exponent e) (8 * SmallWork.exponent e)

def fee (e N : ℕ) (t : TopQuestion d) {r : t.plain.Reply} (hr : t.plain.Exact r) :=
  SmallWork.full ((projectedCap d N)^8) e (t.rounds (t.matched hr).finalPairs.visits + 1)

theorem priced (t : TopQuestion d) (h : t.measure ≤ N) {r : t.plain.Reply}
    (hr : t.plain.Exact r) : fee e N t hr ≤ (charge e).eval (Scales.mk d).F N := by
  apply le_trans (SmallWork.full_bound
    ((t.min_measure.trans (t.size_cap h)).trans (Nat.le_self_pow (by decide) _))
    e (t.sweep_count h hr))
  rw [← pow_mul,projectedCap,mul_pow]
  exact le_rfl

end AffineWork
end GI.Faithful
