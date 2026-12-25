module

public import GIReduce.Bound.Cyclic.Reduced
public import GIReduce.Bound.Enumeration.Inflation.Ordinary

@[expose] public section

/-!
# Lifting an ordinary projection through the cyclic tests

Only the ordinary residual call needs a new price hypothesis. The
listing, scans, power tests and affine sweep retain their existing
implementations and their individual proved upper bounds.
-/

namespace GI.Enumeration.Cyclic

open GI.Bound GI.Faithful

variable {d k : ℕ} {a : Monomial}

def WidePriced (W : WideQuotient d k) (p : Monomial) : Prop :=
  ∀ n t h, (W.run n t h).2 ≤ p.eval (workScale d) n

def UnlistedPriced (U : Unlisted d k) (p : Monomial) : Prop :=
  ∀ n t h, (U.run n t h).2 ≤ p.eval (workScale d) n

theorem wide (hd : 5 ≤ d) (A : OrdinaryProjection d k) (ha : A.Correct) (e : ℕ)
    (hp : OrdinaryPriced A a) :
    WidePriced (A.extend ha e) (OrdinaryProjection.envelope e a) := by
  intro n t h
  have hh := h.1.1.1
  have h₂ := (by decide : 2 ≤ 16).trans (t.min_measure.trans hh.1)
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) h₂)
  rw [Monomial.substitute_eval, show (Monomial.mk 0 13).eval (workScale d) n = n ^ 13 by
    simp [Monomial.eval]]
  exact Nat.add_le_add (ordinary_price hd A e hp (t.plain_small hh) t.plain_empty)
    ((AffineWork.priced t hh.1 _).trans (old_eval_le hd _ _))

theorem unlisted (hd : 5 ≤ d) (W : WideQuotient d k) (e : ℕ) (hp : WidePriced W a) :
    UnlistedPriced (W.extend e) (WideQuotient.price e a) := by
  intro n t h
  have hh := h.1.1.1
  have h₂ := (by decide : 2 ≤ 16).trans (t.min_measure.trans hh)
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) h₂)
  dsimp only [WideQuotient.extend]
  apply Nat.add_le_add (scan hd e hh)
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) h₂)
  split
  · exact (t.runPowers_price e ⟨hh, ‹_›⟩).trans
      ((old_eval_le hd _ _).trans (Nat.le_add_right _ _))
  exact (hp _ _ _).trans (Nat.le_add_left _ _)

theorem remaining (hd : 5 ≤ d) (U : Unlisted d k) (e : ℕ) (hp : UnlistedPriced U a) :
    ProjectionPriced (U.extend e) ((Unlisted.charge e).plus a) := by
  intro n t h
  have hn := t.min_measure.trans h.1.1
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) (by omega))
  dsimp only [Unlisted.extend]
  split
  · exact (listing hd e h.1.1).trans (Nat.le_add_right _ _)
  split
  · exact (scan hd e h.1.1).trans (Nat.le_add_right _ _)
  exact Nat.add_le_add (scan hd e h.1.1) (hp _ _ _)

def price (e : ℕ) (p : Monomial) : Monomial :=
  (Unlisted.charge e).plus (WideQuotient.price e (OrdinaryProjection.envelope e p))

def projection (A : OrdinaryProjection d k) (ha : A.Correct) (e : ℕ) : Projection d k :=
  ((A.extend ha e).extend e).extend e

theorem correct (A : OrdinaryProjection d k) (ha : A.Correct) (e : ℕ) :
    (projection A ha e).Correct :=
  Unlisted.correct _ (WideQuotient.correct _ (A.correct ha))

theorem priced (hd : 5 ≤ d) (A : OrdinaryProjection d k) (ha : A.Correct) (e : ℕ)
    (hp : OrdinaryPriced A a) : ProjectionPriced (projection A ha e) (price e a) :=
  remaining hd _ e (unlisted hd _ e (wide hd A ha e hp))

end GI.Enumeration.Cyclic
