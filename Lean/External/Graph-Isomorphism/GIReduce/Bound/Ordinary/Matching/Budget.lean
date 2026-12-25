module

public import GIReduce.Bound.Ordinary.Matching.Blocked
public import GIReduce.Bound.Ordinary.Layers.Budget

@[expose] public section

/-!
# One budget for the complete and partial matching reductions

Only the degree, length, work and call bounds are enlarged. The
top allowance and the exponent for the small-index branch are
unchanged. Thus a pretest never grants itself additional top room.
-/

namespace GI.Faithful.Ordinary.Rules

open GI.Bound GI.Tables GI.Faithful.Ordinary.Matching

variable (c : Rules) (r : Rates) (a b e : ℕ)

def withMatching : Rules := c.enlarged
    { work := (Layers.triple.product (scanPrice a e)).plus
        ((returnCost a b e r).plus c.prices.work)
      calls := (returnCalls a r).plus c.prices.calls
      bits := (Matching.bits r (extent a)).plus (c.withLayers a b e).prices.bits }
    ((Matching.base r (extent a)).plus (Perfect.base a c))

variable {d : ℕ} (j : Internal d)

theorem matching_bits :
    (Matching.bits r (extent a)).eval (Scales.mk d).P j.measure +
      (c.withLayers a b e).prices.bits.eval (Scales.mk d).P j.measure ≤
      (c.withMatching r a b e).prices.bits.eval (Scales.mk d).P j.measure :=
  Monomial.plus_eval _ _ (Scales.mk d).P_pos ((by decide : 2 ≤ 16).trans j.min_measure)

theorem matching_calls :
    (returnCalls a r).eval (Scales.mk d).P j.measure +
      c.prices.calls.eval (Scales.mk d).P j.measure ≤
      (c.withMatching r a b e).prices.calls.eval (Scales.mk d).P j.measure :=
  Monomial.plus_eval _ _ (Scales.mk d).P_pos ((by decide : 2 ≤ 16).trans j.min_measure)

theorem matching_work :
    j.measure^3 * (scanPrice a e).eval (Scales.mk d).F j.measure +
      ((returnCost a b e r).eval (Scales.mk d).F j.measure +
      c.prices.work.eval (Scales.mk d).F j.measure) ≤
      (c.withMatching r a b e).prices.work.eval (Scales.mk d).F j.measure := by
  have hn := (by decide : 2 ≤ 16).trans j.min_measure
  have ht := (Scales.mk d).F_pos
  rw [← Layers.triple_eval (Scales.mk d).F,← Monomial.product_eval]
  exact (Nat.add_le_add_left (Monomial.plus_eval _ _ ht hn) _).trans
    (Monomial.plus_eval _ _ ht hn)

theorem matching_base :
    (Matching.base r (extent a)).eval (Scales.mk d).P (Nat.clog 2 j.measure+1) +
      (Perfect.base a c).eval (Scales.mk d).P (Nat.clog 2 j.measure+1) ≤
    (c.withMatching r a b e).base.eval (Scales.mk d).P (Nat.clog 2 j.measure+1) :=
  Monomial.plus_eval _ _ (Scales.mk d).P_pos (Frame.log_pos j)

theorem matching_degree :
    c.base.eval (Scales.mk d).P (Nat.clog 2 j.measure+1) ≤
    (c.withMatching r a b e).base.eval (Scales.mk d).P (Nat.clog 2 j.measure+1) :=
  (c.enlarged_base a b e (d := d) _ (Nat.succ_pos _)).trans
    ((Nat.le_add_left _ _).trans (c.matching_base r a b e j))

theorem matching_length :
    c.prices.bits.eval (Scales.mk d).P j.measure ≤
      (c.withMatching r a b e).prices.bits.eval (Scales.mk d).P j.measure :=
  (Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans ((c.layer_bits a b e j).trans
    ((Nat.le_add_left _ _).trans (c.matching_bits r a b e j))))

def kit (ord : Simple.ExceptionalOrder.{0} d a) (V : Inflated.AffineSolver d c.index)
    (hp : V.Priced b) (T : Tables.Reduction r d) (ht : T.Correct) (hc : T.Priced) :
    Kit c (c.withMatching r a b e) r j a b :=
  let s := c.access a b e j ord V hp
  let h := (Nat.le_add_left _ _).trans (c.matching_bits r a b e j)
  let k := c.matching_base r a b e j
  { prior :=
      { support := ⟨s.support.bits.trans h,(Nat.le_add_left _ _).trans k⟩
        order := ord
        affine := V
        price := hp
        packet := s.packet.trans h
        ambient := by rw [withMatching,enlarged]
        index := by rw [withMatching,enlarged] }
    extra :=
      { support := ⟨(Nat.le_add_right _ _).trans (c.matching_bits r a b e j),
          (Nat.le_add_right _ _).trans k⟩
        ambient := by rw [withMatching,enlarged]
        index := by rw [withMatching,enlarged] }
    service := T
    correct := ht
    priced := hc }

end GI.Faithful.Ordinary.Rules
