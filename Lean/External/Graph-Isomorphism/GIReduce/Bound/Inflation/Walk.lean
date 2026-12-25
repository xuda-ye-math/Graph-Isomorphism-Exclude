module

public import GIReduce.Bound.Inflation.Step

@[expose] public section

/-!
# Solving an ordinary small-index question by one backward walk

The cost ledger charges each normal search probe and its stable
derived calculation, then the comparison on the returned section.
The terminal listing has a trivial base group. All generator lists
are bounded on the original permutation domain throughout.
-/

namespace GI.Faithful.Inflated

open GI.Faithful.Layer GI.Tables

variable {d k N a b e r : ℕ} {t : TopQuestion d} (h : SmallIndex k N t)
    (he : t.J.cyclicLifts = []) (s : Access d k a b e)
    {B : Slice t.J} (hb : t.J.cover.denominator ≤ B.group)

def probe (z : B.Found (.full t.J)) :=
  z.visits * (Fixed.AtomSearch.units t.J.degree + t.J.degree^2 + 1) + 1

include h in
theorem probe_bound (z : B.Found (.full t.J)) : probe z ≤ (capacity d k a N)^6 := by
  have he : 16 ≤ capacity d k a N := enough h.1
  have h₂ : 2 ≤ capacity d k a N := by omega
  have hd := t.degree_le
  have hs := (Layer.grow t h.1 (Nat.pow_le_pow_left (show t.J.degree ≤ t.measure by omega) 2)
    (by decide : 2 ≤ 26*1)).trans (Nat.pow_le_pow_left (base_le d k a N) _)
  have hu : z.visits ≤ (capacity d k a N)^1 :=
    (Nat.le_add_right _ _).trans (z.bound.trans ((Slice.full t.J).rank_bound.trans hs))
  have ha := (Layer.atom_units t h.1).trans (Nat.pow_le_pow_left (base_le d k a N) _)
  have h₁ := Size.one (show 1 ≤ capacity d k a N by omega)
  exact Size.plus h₂ (Size.mul hu (Size.plus h₂ (Size.plus h₂ ha hs) h₁)) h₁

def walk : {B : Slice t.J} → t.J.cover.denominator ≤ B.group →
    Chain (allowance d N) B → t.AtSlice B
  | _, _, .done B ht => entry t B ht
  | _, hb, .step _ z m next =>
    charge (step h he s hb z.strict.le m (walk (hb.trans z.strict.le) next)) (probe z)

variable (P : Chain (allowance d N) B)

theorem walk_length {x : GeneratorCoset (t.Source × t.Source)}
    (hx : (walk h he s hb P).data.answer = some x) : x.generators.length ≤ t.measure^108 := by
  cases P with
  | done B ht => exact entry_length ht hx
  | step B z m next =>
    exact step_length h he s hb z.strict.le m (walk h he s (hb.trans z.strict.le) next) hx

def levelExponent (k a b e r : ℕ) := max (stepExponent k a b e r) 6 + 1

theorem walk_price (hp : ∀ D h, (s.direct D h).Priced r) :
    (walk h he s hb P).data.visits ≤ P.levels * (capacity d k a N)^levelExponent k a b e r := by
  have h₂ : 2 ≤ capacity d k a N := (by decide : 2 ≤ 16).trans (enough h.1)
  induction P with
  | done B ht =>
    rw [walk,Chain.levels,one_mul]
    exact (entry_visits ht).trans (Size.up h₂ (visit_bound h) (by unfold levelExponent; omega))
  | step B z m next ih =>
    rw [walk,Chain.levels,Nat.succ_mul]
    change _ + probe z ≤ _
    apply le_trans (Nat.add_le_add (step_price h he s hb z.strict.le m _ hp)
      (probe_bound (a := a) h z))
    rw [Nat.add_assoc]
    exact Nat.add_le_add (ih _) (Size.plus h₂ le_rfl le_rfl)

def outcome : t.AtSlice (Slice.start t.J) :=
  walk h he s le_rfl (Chain.build _ _ le_rfl)

theorem full_answer : t.Good (t.finishPairs (outcome h he s).data) :=
  (outcome h he s).finish

theorem outcome_price (hp : ∀ D h, (s.direct D h).Priced r) :
    (outcome h he s).data.visits ≤ (capacity d k a N)^(1+levelExponent k a b e r) := by
  let P := Chain.build (allowance d N) (Slice.start t.J) le_rfl
  have h₂ := (by decide : 2 ≤ 16).trans t.min_measure
  have hd := t.degree_le
  have hm := Nat.pow_le_pow_left (by omega : t.J.degree ≤ t.measure) 2
  have hu := Size.plus h₂ hm (Size.one (by omega : 1 ≤ t.measure))
  have hl := P.levels_bound.trans ((Size.up h₂ hu (by decide : 3 ≤ 26)).trans (Layer.base t h.1))
  exact (walk_price h he s le_rfl P hp).trans
    (Size.mul (Size.one (hl.trans (base_le d k a N))) le_rfl)

end GI.Faithful.Inflated
