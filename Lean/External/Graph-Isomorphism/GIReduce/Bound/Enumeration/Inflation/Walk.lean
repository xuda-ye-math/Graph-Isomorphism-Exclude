module

public import GIReduce.Bound.Enumeration.Inflation.StepPrice
public import GIReduce.Bound.Inflation.Walk

@[expose] public section

/-!
# The backward walk at the new diagonal price

Use the same computed chief series and normal search probes as the
ordinary projection. The length charged at each step stays bounded
on the initial pair of covers.
-/

noncomputable section

namespace GI.Enumeration.Inflation

open GI.Faithful GI.Faithful.Layer GI.Tables GI.Simple

variable {d k N b : ℕ} {t : TopQuestion d} {B : Slice t.J}

open GI.Faithful.Inflated (Chain AffineSolver probe)

variable (main : GI.CFSG.Factors) (hd : 5 ≤ d) (h : SmallIndex k N t) (he : t.J.cyclicLifts = [])
    (A : AffineSolver d k) (ha : A.Priced b) (e : ℕ)
    (hb : t.J.cover.denominator ≤ B.group)

include h in
theorem probe_bound (hd : 5 ≤ d) (z : B.Found (.full t.J)) :
    probe z ≤ (capacity d k N)^6 := by
  have hm : 16 ≤ capacity d k N := enough k (t.min_measure.trans h.1)
  have h₂ : 2 ≤ capacity d k N := by omega
  have hx := t.degree_le
  have hs := (Layer.grow t h.1 (Nat.pow_le_pow_left (show t.J.degree ≤ t.measure by omega) 2)
    (by decide : 2 ≤ 26*1)).trans (Nat.pow_le_pow_left (ordinary_le hd k N) _)
  have hu : z.visits ≤ (capacity d k N)^1 :=
    (Nat.le_add_right _ _).trans (z.bound.trans ((Slice.full t.J).rank_bound.trans hs))
  have ht := (Layer.atom_units t h.1).trans (Nat.pow_le_pow_left (ordinary_le hd k N) _)
  have h₁ := Size.one (show 1 ≤ capacity d k N by omega)
  exact Size.plus h₂ (Size.mul hu (Size.plus h₂ (Size.plus h₂ ht hs) h₁)) h₁

def walk : {B : Slice t.J} → t.J.cover.denominator ≤ B.group →
    Chain (allowance d N) B → t.AtSlice B
  | _, _, .done B ht => Inflated.entry t B ht
  | _, hb, .step _ z m next =>
    Inflated.charge (step main hd h he A ha e hb z.strict.le m (walk (hb.trans z.strict.le) next)) (probe z)

variable (P : Chain (allowance d N) B)

theorem walk_length {x : GeneratorCoset (t.Source × t.Source)}
    (hx : (walk main hd h he A ha e hb P).data.answer = some x) : x.generators.length ≤ t.measure^108 := by
  cases P with
  | done B ht => exact Inflated.entry_length ht hx
  | step B z m next =>
    exact step_length main hd h he A ha e hb z.strict.le m (walk main hd h he A ha e (hb.trans z.strict.le) next) hx

def levelExponent (k b e : ℕ) := max (stepExponent k b e) 6 + 1

theorem walk_price :
    (walk main hd h he A ha e hb P).data.visits ≤ P.levels * (capacity d k N)^levelExponent k b e := by
  have h₂ : 2 ≤ capacity d k N :=
    (by decide : 2 ≤ 16).trans (enough k (t.min_measure.trans h.1))
  induction P with
  | done B ht =>
    rw [walk,Chain.levels,one_mul]
    exact (Inflated.entry_visits ht).trans
      (Size.up h₂ (visit_bound h hd) ((le_max_right _ _).trans (Nat.le_succ _)))
  | step B z m next ih =>
    rw [walk,Chain.levels,Nat.succ_mul]
    change _ + probe z ≤ _
    apply le_trans (Nat.add_le_add (step_price main hd h he A ha e hb z.strict.le m _)
      (probe_bound h hd z))
    rw [Nat.add_assoc]
    exact Nat.add_le_add (ih _) (Size.plus h₂ le_rfl le_rfl)

def outcome : t.AtSlice (Slice.start t.J) :=
  walk main hd h he A ha e le_rfl (Chain.build _ _ le_rfl)

theorem full_answer : t.Good (t.finishPairs (outcome main hd h he A ha e).data) :=
  (outcome main hd h he A ha e).finish

theorem outcome_price :
    (outcome main hd h he A ha e).data.visits ≤ (capacity d k N)^(1+levelExponent k b e) := by
  let P := Chain.build (allowance d N) (Slice.start t.J) le_rfl
  have h₂ := (by decide : 2 ≤ 16).trans t.min_measure
  have hx := t.degree_le
  have hm := Nat.pow_le_pow_left (by omega : t.J.degree ≤ t.measure) 2
  have hu := Size.plus h₂ hm (Size.one (by omega : 1 ≤ t.measure))
  have hl := P.levels_bound.trans ((Size.up h₂ hu (by decide : 3 ≤ 26)).trans (Layer.base t h.1))
  exact (walk_price main hd h he A ha e le_rfl P).trans
    (Size.mul (Size.one (hl.trans (ordinary_le hd k N))) le_rfl)

end GI.Enumeration.Inflation
