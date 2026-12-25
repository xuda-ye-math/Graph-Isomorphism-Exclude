module

public import GIReduce.Bound.Cyclic.Size

@[expose] public section

/-!
# Discharging the projection under a linear logarithmic promise

If the logarithmic index is at most d + 2 + ceil(log₂ N), then
the actual index is at most F N. The repeated quotient tests fit
the allotted price without a call to an external solver. The proof
does not extend a linear promise to higher powers of that expression.
-/

namespace GI.Faithful

open GI.Bound

variable {d k N : ℕ}

def FitsPowers (N : ℕ) (t : TopQuestion d) :=
  t.measure ≤ N ∧ t.J.cyclicIndex ≤ projectedCap d N

theorem SmallIndex.fitsPowers {t : TopQuestion d} (hd : 5 ≤ d) (hk : k ≤ 1)
    (h : SmallIndex k N t) : FitsPowers N t := by
  have hn := t.min_measure.trans h.1
  have hs : d + 3 ≤ d * loglogUp d := by
    have he : 2 ≤ loglogUp d := (by decide : 2 ≤ loglogUp 5).trans (loglogUp_mono hd)
    exact le_trans (by omega : d + 3 ≤ d * 2) (Nat.mul_le_mul_left _ he)
  have ht := h.2.trans (Nat.pow_le_pow_right (by omega : 0 < d + 2 + Nat.clog 2 N) hk)
  rw [pow_one] at ht
  refine ⟨h.1,?_⟩
  rw [t.J.cyclicIndex_eq,Subgroup.index_eq_card]
  apply le_trans (Nat.le_pow_clog (by decide : 1 < 2) _)
  apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) ht)
  rw [pow_add]
  apply le_trans (Nat.mul_le_mul_left _ (Binary.pow_clog_le (by omega : 1 < N)))
  rw [← mul_assoc, ← pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hs)

namespace TopQuestion

variable (t : TopQuestion d) (e : ℕ)

def runPowers (N : ℕ) (_ : FitsPowers N t) : t.Reply × ℕ :=
  let r := t.tested
  (t.finishPairs r,SmallWork.full ((projectedCap d N)^2) e (t.rounds r.visits))

theorem runPowers_good (h : FitsPowers N t) : t.Good (t.runPowers e N h).1 := t.byPowers_good

theorem runPowers_price (h : FitsPowers N t) :
    (t.runPowers e N h).2 ≤ (CyclicWork.charge e).eval (Scales.mk d).F N :=
  CyclicWork.fits t h.1

theorem runPowers_domains (h : FitsPowers N t) (j : ℕ) (ha : 0 < j)
    (hb : j ≤ t.J.degree + 1) :
    (t.J.level j).order ≤ (projectedCap d N)^2 ∧
      (t.domain j).points.length ≤ (projectedCap d N)^4 :=
  ⟨t.level_cap h.1 ha hb h.2,t.domain_cap h.1 h.2 ha hb⟩

end TopQuestion

namespace Projection

variable (e : ℕ) (hd : 5 ≤ d) (hk : k ≤ 1)

def linear : Projection d k where
  run N t h := t.runPowers e N (SmallIndex.fitsPowers hd hk h.1)

theorem linear_correct : (linear e hd hk).Correct :=
  fun _ t h => t.runPowers_good _ (SmallIndex.fitsPowers hd hk h.1)

theorem linear_priced : (linear e hd hk).Priced (CyclicWork.charge e) :=
  fun _ t h => t.runPowers_price _ (SmallIndex.fitsPowers hd hk h.1)

theorem solve_linear (t : TopQuestion d) (h : SmallIndex k N t) :
    t.Good ((linear e hd hk).solve N t h).1 ∧
      ((linear e hd hk).solve N t h).2 ≤ (price (CyclicWork.charge e)).eval (Scales.mk d).F N :=
  ⟨correct _ (linear_correct e hd hk) h,priced _ hd (linear_priced e hd hk) h⟩

end Projection
end GI.Faithful
