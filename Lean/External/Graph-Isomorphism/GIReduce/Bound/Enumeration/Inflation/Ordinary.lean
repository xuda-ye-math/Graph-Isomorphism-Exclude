module

public import GIReduce.Bound.Cyclic.Ordinary
public import GIReduce.Bound.Enumeration.Projection

@[expose] public section

/-!
# Ordinary top projections with an enumeration cost bound

The comparison uses its existing listing and relative-index scans.
The residual algorithm sees only requests on which both scans fail.
Its work is charged directly at the enumeration scale.
-/

namespace GI.Enumeration

open GI.Bound GI.Faithful

variable {d k N : ℕ} {a : Monomial} {t : TopQuestion d}

def OrdinaryPriced (A : OrdinaryProjection d k) (p : Monomial) : Prop :=
  ∀ n x h he, (A.run n x h he).2 ≤ p.eval (workScale d) n

namespace Cyclic

theorem old_eval_le (hd : 5 ≤ d) (m : Monomial) (n : ℕ) :
    m.eval (Scales.mk d).F n ≤ m.eval (workScale d) n :=
  m.monotone (old_work_le hd) le_rfl

theorem scan (hd : 5 ≤ d) (e : ℕ) (h : t.measure ≤ N) :
    SmallWork.scan (projectedCap d N) e ≤ (Unlisted.charge e).eval (workScale d) N := by
  have hm := t.min_measure.trans (t.size_cap h)
  apply le_trans _ (old_eval_le hd _ _)
  rw [Unlisted.charge_eq]
  exact Tables.Size.up (by omega) (SmallWork.scan_bound hm e)
    (by unfold SmallWork.exponent; omega)

theorem listing (hd : 5 ≤ d) (e : ℕ) (h : t.measure ≤ N) :
    SmallWork.full (projectedCap d N) e t.visits ≤ (Unlisted.charge e).eval (workScale d) N := by
  apply le_trans _ (old_eval_le hd _ _)
  rw [Unlisted.charge_eq]
  exact SmallWork.full_bound (t.min_measure.trans (t.size_cap h)) e (t.visits_cap h)

variable (hd : 5 ≤ d) (A : OrdinaryProjection d k) (e : ℕ) (ha : OrdinaryPriced A a)

include hd ha

theorem compare_price (h : NeedsLayers k N t) (he : t.J.cyclicLifts = []) :
    (A.compare e N t h he).2 ≤ ((Unlisted.charge e).plus a).eval (workScale d) N := by
  have hn := t.min_measure.trans h.1.1
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) (by omega))
  unfold OrdinaryProjection.compare
  dsimp only
  split
  · exact (listing hd e h.1.1).trans (Nat.le_add_right _ _)
  split
  · exact (scan hd e h.1.1).trans (Nat.le_add_right _ _)
  exact Nat.add_le_add (scan hd e h.1.1) (ha _ _ _ _)

theorem ordinary_price (h : SmallIndex k N t) (he : t.J.cyclicLifts = []) :
    (A.solve e N t h he).2 ≤ (OrdinaryProjection.price e a).eval (workScale d) N := by
  have hn : 2 ≤ N := le_trans (by decide) (t.min_measure.trans h.1)
  unfold OrdinaryProjection.price Projection.price
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) hn)
  dsimp only [OrdinaryProjection.solve]
  apply Nat.add_le_add
  · change _ ≤ workScale d ^ 0 * N ^ 5
    rw [Nat.pow_zero, Nat.one_mul]
    exact t.quick_charge.trans (Nat.pow_le_pow_left h.1 _)
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) hn)
  split
  · exact Nat.zero_le _
  split
  · exact (exhaustive_fee hd ‹_›).trans
      ((Monomial.mono_size _ _ h.1).trans (Nat.le_add_right _ _))
  exact (compare_price hd A e ha _ _).trans (Nat.le_add_left _ _)

end Cyclic
end GI.Enumeration
