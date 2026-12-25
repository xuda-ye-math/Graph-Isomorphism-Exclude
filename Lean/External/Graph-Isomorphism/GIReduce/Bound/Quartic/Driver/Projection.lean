module

public import GIReduce.Bound.Small.Projection
public import GITheory.Bound.Quartic.Scale

@[expose] public section

/-!
# The price of a top projection of small index

The quick check and affordable enumeration have explicit charges.
The service price is needed only when both of these tests fail.
-/

namespace GI.Quartic

open GI.Bound GI.Faithful

variable {d k N : ℕ} {t : TopQuestion d}

def ProjectionPriced (S : Projection d k) (p : Monomial) : Prop :=
  ∀ n x h, (S.run n x h).2 ≤ p.eval (workScale d) n

theorem exhaustive_fee (hd : 5 ≤ d) (ha : t.affordable) :
    t.exhaustiveCharge ≤ Monomial.eval ⟨13, 19⟩ (workScale d) t.measure := by
  have hw : 32 ≤ workScale d := Nat.pow_le_pow_right (by decide : 0 < 2)
    (hd.trans (Nat.le_self_pow (by decide : 4 ≠ 0) d))
  have hc : t.cardinalBound ≤ workScale d :=
    (t.cardinalBound_le ha).trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_self_pow (by decide) _))
  have hn := t.min_measure
  have hw' : workScale d ≤ workScale d * t.measure := Nat.le_mul_of_pos_right _ (by omega)
  have hn' : t.measure ≤ workScale d * t.measure := Nat.le_mul_of_pos_left _ (work_pos _)
  have hl := t.lists_le
  have hcharge := Enumeration.charge_bound (hw.trans hw') t.card_le
    (hc.trans hw') t.left t.right (by omega) (by omega)
  rw [Nat.mul_pow] at hcharge
  change _ ≤ workScale d ^ 13 * t.measure ^ (13 + 6)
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

end GI.Quartic
