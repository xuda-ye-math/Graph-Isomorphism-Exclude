module

public import GIReduce.Bound.Quartic.Inflation.Chief

@[expose] public section

/-!
# Uniform comparison cost on the normal chain

The listed and solvable cases use their existing computations.
A nonsolvable elementary layer calls the bounded affine algorithm.
All perfect layers use the small-domain solver directly.
-/

namespace GI.Quartic.Inflation

open GI.Faithful GI.Faithful.Layer GI.Tables GI.Simple

variable {d k N b : ℕ} {t : TopQuestion d} {B U : Slice t.J}

open GI.Faithful.Inflated (Mode AffineSolver)

variable (h : SmallIndex k N t) (he : t.J.cyclicLifts = [])
    (A : AffineSolver d k) (ha : A.Priced b) (e : ℕ)
    (hb : t.J.cover.denominator ≤ B.group) (hu : B.group ≤ U.group)
    (m : Mode (allowance d N) B U) (z : t.AtSlice U)

def step : t.AtSlice B :=
  match m with
  | .basic (.listed _) => TopQuestion.AtSlice.step B hu z
  | .basic (.linear hs v) => Inflated.linear hu z (t.leaves B U hs v)
  | .vector _v _ _ => Inflated.linear hu z (Inflated.leaves t h he B U hb A ha)
  | .chief w _ => chief e w z

theorem step_length {x : GeneratorCoset (t.Source × t.Source)}
    (hx : (step h he A ha e hb hu m z).data.answer = some x) :
    x.generators.length ≤ t.measure^108 := by
  cases m with
  | basic m =>
    cases m with
    | listed => exact (TopQuestion.AtSlice.step_length B hu z hx).trans t.step_cap
    | linear hs v => exact Inflated.linear_length hu z (t.leaves B U hs v) hx
  | vector v _ _ =>
    exact Inflated.linear_length hu z (Inflated.leaves t h he B U hb A ha) hx
  | chief w _ => exact chief_length e w z hx

def stepExponent (k b e : ℕ) :=
  max (6 + (max 1 (max 200 b) + 1)) (chiefExponent k e)

include h in
theorem visit_bound (hd : 5 ≤ d) : 2^(6*t.q) ≤ (capacity d k N)^6 := by
  rw [Nat.mul_comm,pow_mul]
  exact Nat.pow_le_pow_left ((stages_count t h.1).trans (ordinary_le hd k N)) _

theorem affine_bound (hd : 5 ≤ d) : (projectedCap d N)^b ≤ (capacity d k N)^b :=
  Nat.pow_le_pow_left ((Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 26 ≠ 0) _)).trans
    (ordinary_le hd k N)) _


end GI.Quartic.Inflation
