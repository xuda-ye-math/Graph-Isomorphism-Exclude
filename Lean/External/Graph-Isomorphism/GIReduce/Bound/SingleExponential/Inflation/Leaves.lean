module

public import GIReduce.Bound.SingleExponential.Inflation.Scale
public import GIReduce.Bound.Solvable.Affine

@[expose] public section

/-!
# Realizing a bounded affine call on an elementary layer

Each singleton is billed at the new reserve. The bit implementation
must run in a uniform polynomial of this amount. The affine reply
supplies the solution while the machine proof pays its own cost.

The vertex group is encoded on two copies of the initial faithful
domain and its homogeneous generators have already been compressed.
The rate uses the original problem size even after many quotients.
-/

namespace GI.SingleExponential.Inflation

open GI.Faithful GI.Faithful.Layer GI.Faithful.Inflated
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k N : ℕ} (t : TopQuestion d) (h : SmallIndex k N t)
    (he : t.J.cyclicLifts = []) (B U : Slice t.J) (hb : t.J.cover.denominator ≤ B.group)
    [v : B.VectorLayer U]

def leaves (A : AffineSolver d k) :
    AtOne (t.quotient B) (B.passage U v.strict.le) (reserve d N) :=
  fun _ a e hl =>
    let _ := ChiefStep.section_normal (B := B.group) (U := U.group)
    let hg : GammaHat d B.cover.denote := (B.enlarge hb).classBound
    let x := Site.boundedJob t.pairDomain e (B.factor U) hg (B.kernel U v.strict.le) (B.chart U)
    let hf : AffineInput (Site.boundedFrame t.pairDomain e (B.factor U) hg (B.chart U)) k N := by
      have hn : t.affineInput ≤ N^6 := Nat.pow_le_pow_left h.1 _
      refine ⟨t.min_measure.trans h.1,B.characteristic_parameter U hb,?_,?_,?_,?_,?_⟩
      · exact Slice.section_order t B U hb h he
      · rw [pair_card]
        exact t.affineInput_card.trans hn
      · have hs := B.chart_size U
        exact (max_le (hs.1.trans t.affineInput_square) (hs.2.trans t.affineInput_square)).trans hn
      · rw [Site.bounded_points]
        exact t.affineInput_card.trans hn
      · rw [Site.bounded_gens]
        exact (short_pair t.pairDomain hl).trans (t.affineInput_pair.trans hn)
    let r := A.run N x hf
    ⟨⟨Site.shift t.pairDomain e (B.factor U) hg (B.kernel U v.strict.le) (B.chart U) r.1,1⟩,
      Site.shift_exact t.pairDomain e (B.factor U) hg (B.kernel U v.strict.le) (B.chart U) r.1,
      le_rfl,fun _ => reserve d N, by rw [one_mul]⟩

end GI.SingleExponential.Inflation
