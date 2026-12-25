module

public import GIReduce.Bound.Inflation.Prepare
public import GIReduce.Bound.Ordinary.Plain.Ask

@[expose] public section

/-!
# The size of a perfect layer test

The degree of the test is controlled by the actual number of
simple factors in the current chief section. This count can be
much smaller than the log order of the entire question.
-/

namespace GI.Faithful.Layer.PerfectStep

open GI.Simple GI.Tables.Fixed GI.Tables.Fixed.Joint GI.Tables.Fixed.Recognition

variable {d a : ℕ} {J : TopBase d} {B U : Slice J} (w : PerfectStep B U)

/-- The chosen simple normal subgroup and its independent conjugates. -/
def multiplicity := w.context.seed.reps.length

theorem multiplicity_le : w.multiplicity ≤ Nat.clog 2 (B.width U) := by
  rw [B.width_eq U w.chief.strict.le]
  change w.multiplicity ≤ Nat.clog 2 (Nat.card w.context.S)
  rw [Nat.card_congr w.context.seed.split.toEquiv,
    Nat.card_fun,Nat.card_fin]
  have hu := Nat.clog_mono_right 2
    (Nat.pow_le_pow_left (Finite.one_lt_card (α := w.context.seed.T)) w.multiplicity)
  rwa [Nat.clog_pow _ _ (by decide)] at hu

theorem layer_bound :
    w.multiplicity ≤ Nat.clog 2 (Nat.card J.cover.denote) := by
  apply w.multiplicity_le.trans
  rw [B.width_eq U w.chief.strict.le]
  exact Nat.clog_mono_right 2 w.order_le

variable (hd : 5 ≤ d) (bound : ExceptionalOrder.{0} d a)

theorem recovered_degree :
    (w.recover hd bound).1.n ≤ w.multiplicity * (Scales.mk d).P ^ sparseExponent a 0 := by
  let v := w.context.seed
  unfold recover identify
  split
  · rename_i hs
    exact Nat.mul_le_mul_left _ hs
  · rename_i hs
    let y := w.presentation v hd bound (Nat.lt_of_not_ge hs)
    let := v.equality
    let z := y.sample y.search.hit
    exact Nat.mul_le_mul_left w.multiplicity <|
      z.size.2.trans (((Nat.le_add_right _ 2).trans
        (Scales.mk d).degree_le_P).trans (Nat.le_self_pow (by unfold sparseExponent; omega) _))

end GI.Faithful.Layer.PerfectStep
