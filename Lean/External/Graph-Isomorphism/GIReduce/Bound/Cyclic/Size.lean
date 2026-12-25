module

public import GIReduce.Bound.Cyclic.Answer
public import GIReduce.Bound.Small.Unlisted

@[expose] public section

/-!
# Prices for simultaneous cyclic quotient tests

The order test uses the cover and the enlarged denominator at power
one. Each local list has at most j times this order. The anchor domain,
the compressed pair lists and the sum of the visit counts fit the
same polynomial, including one setup per level.
-/

namespace GI.Faithful

open GI.Bound GI.Tables

variable {d N j e : ℕ}

def TopBase.cyclicIndex (J : TopBase d) := (J.level 1).order

theorem TopBase.cyclicIndex_eq (J : TopBase d) : J.cyclicIndex = J.subgroup.index :=
  (J.level 1).order_eq.trans J.level_one

namespace TopQuestion

variable (t : TopQuestion d) (h : t.measure ≤ N) (hj : t.J.cyclicIndex ≤ projectedCap d N)

theorem relation_bound (j : ℕ) :
    t.J.cover.generators.length + (t.J.relations j).length ≤ t.measure := by
  rw [t.J.relations_length]
  simp only [measure,packet,Packet.encode,Packet.bodyCodec,Packet.groupsCodec,Codec.pair,
    Codec.list,List.length_append,List.length_map,Codec.nat_length]
  omega

include h

theorem count_cap : t.J.degree + 1 ≤ projectedCap d N :=
  le_trans (by have := t.degree_le; omega : t.J.degree + 1 ≤ t.measure) (t.size_cap h)

theorem tested_cap : t.tested.visits ≤ (projectedCap d N)^7 := by
  have hn := t.min_measure
  have he : 2^d ≤ projectedCap d N :=
    (Scales.mk d).W_le_F.trans (Nat.le_mul_of_pos_right _ (by omega))
  apply t.tested_visits.trans
  rw [Nat.mul_comm 6 d,pow_mul]
  exact Size.mul (Size.one (t.count_cap h)) (Nat.pow_le_pow_left he 6)

theorem pair_cap (j : ℕ) (r : t.Pairs) {p : GeneratorCoset (t.Source × t.Source)}
    (hp : (t.compareLevel j r).answer = some p) :
    p.generators.length ≤ (projectedCap d N)^6 := by
  have hh := t.size_cap h
  have hn := t.min_measure.trans hh
  have he := t.points_bound.trans (Nat.pow_le_pow_left hh 2)
  apply (t.compare_length j r hp).trans
  rw [show 6 = 3 * 2 from rfl,pow_mul]
  exact Nat.pow_le_pow_left (Size.add (by omega) he he) _

theorem level_cap (ha : 0 < j) (hb : j ≤ t.J.degree + 1)
    (hj : t.J.cyclicIndex ≤ projectedCap d N) :
    (t.J.level j).order ≤ (projectedCap d N)^2 := by
  rw [(t.J.level j).order_eq]
  rw [t.J.cyclicIndex_eq] at hj
  exact (t.J.level_bound j ha).trans
    (Size.mul (Size.one (hb.trans (t.count_cap h))) (Size.one hj))

include hj in
theorem domain_cap (ha : 0 < j) (hb : j ≤ t.J.degree + 1) :
    (t.domain j).points.length ≤ (projectedCap d N)^4 := by
  have hh := t.size_cap h
  have hn := t.min_measure.trans hh
  have he := t.points_bound.trans (Nat.pow_le_pow_left hh 2)
  have hq := t.degree_le.trans hh
  rw [domain_length]
  exact Size.plus (by omega) he (Size.mul (Size.one (by omega : t.q ≤ projectedCap d N))
    (t.level_cap h ha hb hj))

def rounds (v : ℕ) := v + (t.J.degree + 1)

theorem rounds_cap : t.rounds t.tested.visits ≤ ((projectedCap d N)^2)^6 := by
  have hn := t.min_measure.trans (t.size_cap h)
  rw [← pow_mul]
  exact Size.up (by omega) (Size.plus (by omega) (t.tested_cap h)
    (Size.one (t.count_cap h))) (by decide)

end TopQuestion

namespace CyclicWork

def exponent (e : ℕ) := 2 * SmallWork.exponent e

def charge (e : ℕ) := Monomial.mk (exponent e) (exponent e)

theorem charge_eq (e : ℕ) :
    (charge e).eval (Scales.mk d).F N = ((projectedCap d N)^2)^SmallWork.exponent e := by
  rw [← pow_mul,projectedCap,mul_pow]
  rfl

theorem fits (t : TopQuestion d) (h : t.measure ≤ N) :
    SmallWork.full ((projectedCap d N)^2) e (t.rounds t.tested.visits) ≤
      (charge e).eval (Scales.mk d).F N := by
  rw [charge_eq]
  exact SmallWork.full_bound
    ((t.min_measure.trans (t.size_cap h)).trans (Nat.le_self_pow (by decide) _))
    _ (t.rounds_cap h)

end CyclicWork
end GI.Faithful
