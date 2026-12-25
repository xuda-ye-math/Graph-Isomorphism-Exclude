module

public import GIReduce.Bound.Inflation.Chief

@[expose] public section

/-!
# All four comparisons in one traversal

Every branch produces the same matched-pair invariant at the lower
endpoint. Even the perfect branch compresses its result on the
initial faithful domain, so the exponent for a paired packet does
not change from one level to the next.
-/

namespace GI.Faithful.Inflated

open GI.Faithful.Layer GI.Tables GI.Simple

structure Access (d k a b e : ℕ) where
  hd : 5 ≤ d
  order : ExceptionalOrder.{0} d a
  direct : Family (exponentNeeded k a)
  correct : ∀ D h, (direct D h).Correct
  affine : AffineSolver d k
  priced : affine.Priced b

variable {d k N a b e r : ℕ} {t : TopQuestion d} (h : SmallIndex k N t)
    (he : t.J.cyclicLifts = []) (s : Access d k a b e)
    {B U : Slice t.J} (hb : t.J.cover.denominator ≤ B.group)
    (hu : B.group ≤ U.group) (m : Mode (allowance d N) B U) (z : t.AtSlice U)

def step : t.AtSlice B :=
  match m with
  | .basic (.listed _) => TopQuestion.AtSlice.step B hu z
  | .basic (.linear hs v) => linear hu z (t.leaves B U hs v)
  | .vector _v _ _ => linear hu z (leaves t h he B U hb s.affine s.priced)
  | .chief w _ => chief h he s.hd s.order s.direct s.correct e w z

theorem step_length {x : GeneratorCoset (t.Source × t.Source)}
    (hx : (step h he s hb hu m z).data.answer = some x) :
    x.generators.length ≤ t.measure^108 := by
  cases m with
  | basic m =>
    cases m with
    | listed => exact (TopQuestion.AtSlice.step_length B hu z hx).trans t.step_cap
    | linear hs v => exact linear_length hu z (t.leaves B U hs v) hx
  | vector v _ _ => exact linear_length hu z (leaves t h he B U hb s.affine s.priced) hx
  | chief w _ => exact chief_length h he s.hd s.order s.direct s.correct e w z hx

def stepExponent (k a b e r : ℕ) :=
  max (6 + (max 1 (max 200 b) + 1)) (chiefExponent k a e r)

include h in
theorem visit_bound : 2^(6*t.q) ≤ (capacity d k a N)^6 := by
  rw [Nat.mul_comm,pow_mul]
  exact Nat.pow_le_pow_left ((stages_count t h.1).trans (base_le d k a N)) _

theorem affine_bound : (projectedCap d N)^b ≤ (capacity d k a N)^b :=
  Nat.pow_le_pow_left ((Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 26 ≠ 0) _)).trans
    (base_le d k a N)) _

theorem step_price (hp : ∀ D h, (s.direct D h).Priced r) :
    (step h he s hb hu m z).data.visits ≤ z.data.visits +
      (capacity d k a N)^stepExponent k a b e r := by
  have h₂ : 2 ≤ capacity d k a N := (by decide : 2 ≤ 16).trans (enough h.1)
  have hv := visit_bound (a := a) h
  have ha := Size.up h₂ ((t.affineRate_bound h.1).trans (Nat.pow_le_pow_left
    (base_le d k a N) _)) (le_max_left 200 b)
  have hn := Size.up h₂ (affine_bound (d := d) (N := N) (k := k) (a := a) (b := b)) (le_max_right 200 b)
  have h₁ := Size.one (show 1 ≤ capacity d k a N by omega)
  cases m with
  | basic m =>
    cases m with
    | listed =>
      exact (TopQuestion.AtSlice.step_visits B hu z).trans
        (Nat.add_le_add_left (Size.up h₂ hv (by unfold stepExponent; omega)) _)
    | linear hs v =>
      exact (linear_visits hu z (t.leaves B U hs v)).trans
        (Nat.add_le_add_left (Size.up h₂ (Size.mul hv (Size.plus h₂ h₁ ha)) (le_max_left _ _)) _)
  | vector v _ _ =>
    exact (linear_visits hu z (leaves t h he B U hb s.affine s.priced)).trans
      (Nat.add_le_add_left (Size.up h₂ (Size.mul hv (Size.plus h₂ h₁ hn)) (le_max_left _ _)) _)
  | chief w _ =>
    exact (chief_price h he s.hd s.order s.direct s.correct e w z hp).trans
      (Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) (le_max_right _ _)) _)

end GI.Faithful.Inflated
