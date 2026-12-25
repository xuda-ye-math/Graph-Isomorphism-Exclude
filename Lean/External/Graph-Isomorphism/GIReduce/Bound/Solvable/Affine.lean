module

public import GIReduce.Bound.Solvable.Walk
public import GIReduce.Algebra.Finite.Cost.Power.Effective

@[expose] public section

/-!
# The concrete singleton procedure and its dialogue rate

Take the original affine transport procedure with its combined
ledger. The sixth power of the packet size controls all input
lengths. A single uniform exponent then covers every singleton
encountered on the whole chain.
-/

namespace GI.Faithful.TopQuestion

open GI.Faithful.Layer GI.FiniteAlgebra.Dispatch
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d N : ℕ} (t : TopQuestion d)

def affineRate := t.affineInput ^ Cost.combinedExponent

def leaves : t.Leaves t.affineRate :=
  fun B U hs v i a e hl =>
    let _ := ChiefStep.section_normal (B := B.group) (U := U.group)
    let x := Site.job t.pairDomain e (B.factor U) hs (B.kernel U v.strict.le) (B.chart U)
    let r := Site.answer t.pairDomain e (B.factor U) hs (B.kernel U v.strict.le) (B.chart U)
    ⟨⟨r,1⟩,Site.answer_exact t.pairDomain e (B.factor U) hs (B.kernel U v.strict.le) (B.chart U),le_rfl,fun _ => Cost.affineCombinedUnits x,by
      change _ ≤ 1 * t.affineRate
      rw [one_mul]
      apply Cost.affineCombined_power x t.affineInput_min (v.small.trans t.affineInput_degree)
      · rw [pair_card]
        exact t.affineInput_card
      · have h := B.chart_size U
        exact max_le (h.1.trans t.affineInput_square) (h.2.trans t.affineInput_square)
      · rw [Site.roster t.pairDomain e (B.factor U) hs (B.chart U)]
        exact t.affineInput_card
      · rw [Site.gens t.pairDomain e (B.factor U) hs (B.chart U)]
        exact (short_pair t.pairDomain hl).trans t.affineInput_pair⟩

theorem affineRate_bound (h : t.measure ≤ N) : t.affineRate ≤ (allowance d N)^200 := by
  rw [affineRate,affineInput,← pow_mul]
  exact Layer.grow t h le_rfl (by decide)

variable {r : (t.quotientTask N).Reply} (hr : (t.quotientTask N).Exact r)

abbrev back := t.returnFrom t.leaves hr

theorem back_visits : (t.back hr).result.data.visits ≤ (t.chain N).levels * 2^(6*t.q) :=
  t.return_visits _ hr

theorem back_billed : (t.back hr).audit () ≤ (t.back hr).result.data.visits * t.affineRate :=
  (t.back hr).billed

theorem back_good : t.Good (t.finishPairs (t.back hr).result.data) := t.return_good _ _

end GI.Faithful.TopQuestion
