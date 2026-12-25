module

public import GIReduce.Bound.Inflation.Stage
public import GIReduce.Bound.Ordinary.Perfect.Valid

@[expose] public section

/-!
# Small affine sections inside large ordinary questions

Only the current elementary layer needs to pass the logarithmic
size test. No bound on the log order of the full group is used.
-/

namespace GI.Faithful.Ordinary.Layers

open GI.Faithful.Layer GI.Faithful.Inflated
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k b : ℕ} (t : TopQuestion d) (B U : Slice t.J)

def Bounded (k : ℕ) : Prop :=
  Nat.clog 2 (B.width U) ≤ (d + 2 + Nat.clog 2 t.measure)^k

instance boundedTest (k : ℕ) : Decidable (Bounded t B U k) := by
  unfold Bounded
  infer_instance

variable (hb : t.J.cover.denominator ≤ B.group)
    [v : B.VectorLayer U] (h : Bounded t B U k)

def leaves (A : AffineSolver d k) (hp : A.Priced b) :
    AtOne (t.quotient B) (B.passage U v.strict.le) ((projectedCap d t.measure)^b) :=
  fun _ a e hl =>
    let _ := ChiefStep.section_normal (B := B.group) (U := U.group)
    let hg : GammaHat d B.cover.denote := (B.enlarge hb).classBound
    let x := Site.boundedJob t.pairDomain e (B.factor U) hg (B.kernel U v.strict.le) (B.chart U)
    let hf : AffineInput (Site.boundedFrame t.pairDomain e (B.factor U) hg (B.chart U)) k t.measure := by
      have hn : t.affineInput ≤ t.measure^6 := le_rfl
      refine ⟨t.min_measure,B.characteristic_parameter U hb,?_,?_,?_,?_,?_⟩
      · have hu := h
        rw [Bounded,B.width_eq U v.strict.le] at hu
        exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hu
      · rw [pair_card]
        exact t.affineInput_card.trans hn
      · have hs := B.chart_size U
        exact (max_le (hs.1.trans t.affineInput_square) (hs.2.trans t.affineInput_square)).trans hn
      · rw [Site.bounded_points]
        exact t.affineInput_card.trans hn
      · rw [Site.bounded_gens]
        exact (short_pair t.pairDomain hl).trans (t.affineInput_pair.trans hn)
    let r := A.run t.measure x hf
    ⟨⟨Site.shift t.pairDomain e (B.factor U) hg (B.kernel U v.strict.le) (B.chart U) r.1,1⟩,
      Site.shift_exact t.pairDomain e (B.factor U) hg (B.kernel U v.strict.le) (B.chart U) r.1,
      le_rfl,fun _ => r.2,by
        change r.2 ≤ 1 * _
        rw [one_mul]
        exact hp t.measure x hf⟩

end GI.Faithful.Ordinary.Layers
