module

public import GIReduce.Bound.Ordinary.Linear.Cases

@[expose] public section

/-!
# Charging the ordinary kernel chain

Each level reserves a check for every possible paired generator.
The group probes, listed layer visits and affine equation charges
use the original packet. Reading the external answer has a separate
price, based on the size of the new request.
-/

namespace GI.Faithful.TopQuestion

open GI.Tables GI.Faithful.Layer

variable {d cap : ℕ} (t : TopQuestion d) {T : Slice t.J}
    (p : Stairs cap T (.start t.J))

theorem recovered_length (z : (t.before p).pureTop.Reply)
    {a : GeneratorCoset (t.Source × t.Source)}
    (ha : (t.recoverAt p.last p.ascending ((t.before p).read z)).answer = some a) :
    a.generators.length ≤ t.measure^108 := by
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp ha
  have hu := Adjust.liftPair_length (t.relations p.last) t.left t.right
    (RightAction.ofPerm t.faithful) (List.finRange t.points)
    (by rw [RightAction.toPerm_ofPerm]; exact t.faithful_injective) List.mem_finRange c
  rw [List.length_finRange,Fintype.card_fin] at hu
  apply hu.trans
  have h₂ := (by decide : 2 ≤ 16).trans t.min_measure
  have hq := Size.add h₂ t.points_bound t.points_bound
  have hgen := ((t.before p).read_length z c hc).trans
    (Nat.pow_le_pow_left (t.segment_measure _ p.ascending) 4)
  rw [← pow_mul] at hgen
  have hl := t.lists_le
  exact Size.plus h₂ (Size.plus h₂ (Size.plus h₂
    (Size.plus h₂ hgen (Size.one (by omega))) (Size.one (by omega)))
    (Size.mul (Size.one h₂) (t.relations_bound p.last)))
    (Size.mul (Size.one h₂) (Size.mul hq hq))

theorem fromTop_length (z : (t.before p).pureTop.Reply)
    {a : GeneratorCoset (t.Source × t.Source)}
    (ha : (t.fromTop p ((t.before p).read z)).answer = some a) :
    a.generators.length ≤ t.measure^108 :=
  t.carry_length p _ (fun _ => t.recovered_length p z) ha

variable {B : Slice t.J} (p : Stairs cap T B)

def stairSearch := p.probes * (Fixed.AtomSearch.units t.J.degree + t.J.degree^2 + 1) +
  p.levels * (t.measure^108+1)

def stairRounds (visits : ℕ) := t.stairSearch p + visits + 4

def stairFee (e visits : ℕ) :=
  SmallWork.full ((allowance d t.measure)^2) e (t.stairRounds p visits) * t.perVisit

theorem stair_count :
    p.levels ≤ allowance d t.measure ∧ p.probes ≤ allowance d t.measure := by
  have hd := t.degree_le
  have h₂ := (by decide : 2 ≤ 16).trans t.min_measure
  have hm := Nat.pow_le_pow_left (by omega : t.J.degree ≤ t.measure) 2
  have hu := Size.plus h₂ hm (Size.one (by omega : 1 ≤ t.measure))
  exact ⟨p.levels_bound.trans
    ((Size.up h₂ hu (by decide : 3 ≤ 26)).trans (Layer.base t le_rfl)),
    p.probes_bound.trans ((Size.up h₂ (Size.mul hu hm) (by decide)).trans (Layer.base t le_rfl))⟩

theorem stair_search_bound : t.stairSearch p ≤ (allowance d t.measure)^8 := by
  have hn := Layer.min t le_rfl
  have h₂ : 2 ≤ allowance d t.measure := by omega
  obtain ⟨hl,hp⟩ := t.stair_count p
  have hd := t.degree_le
  have hs := Layer.grow t le_rfl (Nat.pow_le_pow_left (by omega : t.J.degree ≤ t.measure) 2)
    (show 2 ≤ 26*1 by decide)
  have hr := Layer.grow t le_rfl (le_refl (t.measure^108)) (show 108 ≤ 26*5 by decide)
  have ho := Size.one (by omega : 1 ≤ allowance d t.measure)
  exact Size.plus h₂ (Size.mul (Size.one hp)
    (Size.plus h₂ (Size.plus h₂ (atom_units t le_rfl) hs) ho))
      (Size.mul (Size.one hl) (Size.plus h₂ hr ho))

theorem stair_rounds {visits : ℕ} (h : visits ≤ p.levels * 2^(6*t.q)) :
    t.stairRounds p visits ≤ ((allowance d t.measure)^2)^6 := by
  have hn := Layer.min t le_rfl
  have h₂ : 2 ≤ allowance d t.measure := by omega
  rw [Nat.mul_comm 6 t.q,pow_mul] at h
  have hu := h.trans (Size.mul (Size.one (t.stair_count p).1)
    (Nat.pow_le_pow_left (stages_count t le_rfl) 6))
  rw [← pow_mul]
  exact Size.up h₂ (Size.plus h₂ (Size.plus h₂ (t.stair_search_bound p) hu)
    (Size.one (by omega : 4 ≤ allowance d t.measure))) (by decide)

theorem stair_price (e : ℕ) {visits : ℕ} (h : visits ≤ p.levels * 2^(6*t.q)) :
    t.stairFee p e visits ≤ (Layer.charge (actionRate e)).eval (Scales.mk d).F t.measure := by
  have hn := Layer.min t le_rfl
  have h₀ := SmallWork.full_bound (hn.trans (Nat.le_self_pow (by decide) _))
    e (t.stair_rounds p h)
  rw [← pow_mul] at h₀
  have he := Size.mul h₀ (t.visit_allowance le_rfl)
  refine (Size.up (by omega : 2 ≤ allowance d t.measure) he
    (show _ ≤ 2 * SmallWork.exponent (actionRate e) by
      unfold SmallWork.exponent actionRate
      omega)).trans ?_
  rw [allowance,projectedCap,mul_pow,← pow_mul]
  exact le_rfl

end GI.Faithful.TopQuestion
