module

public import GIReduce.Bound.SingleExponential.Inflation.Leaves
public import GIReduce.Bound.SingleExponential.Projection
public import GIReduce.Bound.Cyclic.Reduced
public import GIReduce.Bound.Inflation.Walk

@[expose] public section

/-!
# A normal walk without a full quotient scan

A zero listing threshold sends every elementary interval to the same
bounded affine solver. On a perfect interval the sparse order test
chooses between a numbered group and natural letters. Each step
retains the full correlated solution on the original two covers.
-/

noncomputable section
namespace GI.SingleExponential.Inflation

open GI.Faithful GI.Faithful.Layer GI.Tables GI.Simple
open GI.Faithful.Inflated (Mode AffineSolver Chain)

variable {d k N : ℕ} {t : TopQuestion d} {B U : Slice t.J}
    (main : GI.CFSG.Factors) (hd : 5 ≤ d) (h : SmallIndex k N t) (he : t.J.cyclicLifts = [])
    (A : AffineSolver d k) (e : ℕ) (hb : t.J.cover.denominator ≤ B.group)
    (hu : B.group ≤ U.group) (m : Mode 0 B U) (z : t.AtSlice U)

theorem width_pos (hu : B.group ≤ U.group) : 0 < B.width U := by
  rw [B.width_eq U hu]
  exact Nat.card_pos

def step : t.AtSlice B :=
  match m with
  | .basic (.listed hzero) => False.elim ((width_pos hu).not_ge hzero)
  | .basic (.linear _ v) => Inflated.linear hu z (leaves t h he B U hb (v := v) A)
  | .vector v _ _ => Inflated.linear hu z (leaves t h he B U hb (v := v) A)
  | .chief w _ => chief main hd N e w z

theorem step_length {x : GeneratorCoset (t.Source × t.Source)}
    (hx : (step main hd h he A e hb hu m z).data.answer = some x) :
    x.generators.length ≤ t.measure ^ 108 := by
  cases m with
  | basic m =>
    cases m with
    | listed hzero => exact False.elim ((width_pos hu).not_ge hzero)
    | linear _ v => exact Inflated.linear_length hu z (leaves t h he B U hb (v := v) A) hx
  | vector v _ _ => exact Inflated.linear_length hu z (leaves t h he B U hb (v := v) A) hx
  | chief w _ => exact chief_length main hd N e w z hx

/-- No administrative prefix or quotient scan is needed to feed the walk. -/
def walk : {B : Slice t.J} → t.J.cover.denominator ≤ B.group → Chain 0 B → t.AtSlice B
  | _, _, .done B ht => Inflated.entry t B ht
  | _, hb, .step _ z m next =>
    step main hd h he A e hb z.strict.le m (walk (hb.trans z.strict.le) next)

theorem walk_length (P : Chain 0 B) {x : GeneratorCoset (t.Source × t.Source)}
    (hx : (walk main hd h he A e hb P).data.answer = some x) : x.generators.length ≤ t.measure ^ 108 := by
  cases P with
  | done B ht => exact Inflated.entry_length ht hx
  | step B z m next =>
    exact step_length main hd h he A e hb z.strict.le m
      (walk main hd h he A e (hb.trans z.strict.le) next) hx

def outcome : t.AtSlice (Slice.start t.J) :=
  walk main hd h he A e le_rfl (Chain.build 0 _ le_rfl)

theorem full_answer : t.Good (t.finishPairs (outcome main hd h he A e).data) :=
  (outcome main hd h he A e).finish

end GI.SingleExponential.Inflation
