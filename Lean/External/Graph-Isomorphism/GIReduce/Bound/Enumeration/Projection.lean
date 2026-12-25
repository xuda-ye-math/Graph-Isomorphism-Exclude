module

public import GIReduce.Bound.Small.Projection
public import GITheory.Bound.Enumeration.Scale

@[expose] public section

/-!
# The small-index projection at the enumeration price

The quick test charges the generator lists. The exhaustive test uses its
own bound on the order of the whole cover. Only the remaining requests
enter the normal chain.
-/

namespace GI.Enumeration

open GI.Bound GI.Faithful

variable {d k N : ℕ} {t : TopQuestion d}

def ProjectionPriced (S : Projection d k) (p : Monomial) : Prop :=
  ∀ n x h, (S.run n x h).2 ≤ p.eval (workScale d) n

theorem exhaustive_fee (hd : 5 ≤ d) (ha : t.affordable) :
    t.exhaustiveCharge ≤ Monomial.eval ⟨13, 19⟩ (workScale d) t.measure :=
  (t.exhaustive_charge hd ha).trans (Monomial.monotone _ (old_work_le hd) le_rfl)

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

theorem of_projection_priced (S : Projection d k) {p : Monomial} (hd : 5 ≤ d)
    (hs : S.Priced p) : ProjectionPriced S p :=
  fun _ _ _ => (hs _ _ _).trans (p.monotone (old_work_le hd) le_rfl)

end GI.Enumeration
