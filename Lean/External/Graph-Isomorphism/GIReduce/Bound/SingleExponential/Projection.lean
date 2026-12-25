module

public import GIReduce.Bound.Small.Projection
public import GITheory.Bound.SingleExponential.Scale

@[expose] public section

/-!
# The small-index projection at the single-exponential price

The quick test charges the generator lists. The exhaustive test uses its
own bound on the order of the whole cover. Only the remaining requests
enter the normal chain.
-/

namespace GI.SingleExponential

open GI.Bound GI.Faithful

variable {d k N : ℕ} {t : TopQuestion d}

def ProjectionPriced (S : Projection d k) (p : Monomial) : Prop :=
  ∀ n x h, (S.run n x h).2 ≤ p.eval (workScale d) n

theorem exhaustive_fee (hd : 5 ≤ d) (ha : t.affordable) :
    t.exhaustiveCharge ≤ Monomial.eval ⟨13, 19⟩ (workScale d) t.measure := by
  let sc := Scales.mk d
  have hw : 32 ≤ sc.W := Nat.pow_le_pow_right (show 0 < 2 by decide) hd
  have hn := t.min_measure
  have hw' : sc.W ≤ sc.W * t.measure := Nat.le_mul_of_pos_right _ (by omega)
  have hn' : t.measure ≤ sc.W * t.measure := Nat.le_mul_of_pos_left _ (by omega)
  have hl := t.lists_le
  have hcharge := Enumeration.charge_bound (le_trans hw hw') t.card_le
    (le_trans (t.cardinalBound_le ha) hw') t.left t.right (by omega) (by omega)
  rw [Nat.mul_pow] at hcharge
  rw [TopQuestion.exhaustiveCharge, Monomial.eval]
  change _ ≤ sc.W ^ 13 * t.measure ^ (13 + 6)
  rw [Nat.pow_add, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ hcharge

theorem projection_price (S : Projection d k) {p : Monomial} (hd : 5 ≤ d)
    (hs : ProjectionPriced S p) (h : SmallIndex k N t) :
    (S.solve N t h).2 ≤ (Projection.price p).eval (workScale d) N := by
  have hn : 2 ≤ N := le_trans (by decide) (t.min_measure.trans h.1)
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) hn)
  apply Nat.add_le_add
  · change _ ≤ workScale d ^ 0 * N ^ 5
    rw [Nat.pow_zero, Nat.one_mul]
    exact t.quick_charge.trans (Nat.pow_le_pow_left h.1 _)
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) hn)
  unfold Projection.remaining
  split
  · exact Nat.zero_le _
  split
  · exact (exhaustive_fee hd ‹_›).trans
      ((Monomial.mono_size _ _ h.1).trans (Nat.le_add_right _ _))
  · exact (hs _ _ _).trans (Nat.le_add_left _ _)

end GI.SingleExponential
