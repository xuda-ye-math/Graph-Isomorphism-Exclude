module

public import GIReduce.Bound.Height.Joined.Quartic.Expanded
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Rates

@[expose] public section

/-!
# Root prices for the complete comparison

The current degree is substituted into the bound on the number of
comparisons before multiplying by their individual costs. The last
ordinary exit and the preparation charges contribute to local work.
The common exit spends at most one additional short request.
-/

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Simple GI.Bound GI.Faithful.Linked

namespace Comparison

def work (rounds check exit fee : Monomial) :=
  (rounds.product (check.plus fee)).plus (fee.plus (check.plus ((exit.plus fee).plus fee)))

def calls (rounds check : Monomial) :=
  (rounds.product check).plus (check.plus ⟨0,0⟩)

variable {T N steps cost extra : ℕ} {rounds check exit fee : Monomial}

theorem work_le (hT : 0 < T) (hN : 2 ≤ N) (hr : steps ≤ rounds.eval T N)
    (he : cost ≤ exit.eval T N) (hf : extra ≤ fee.eval T N) :
    RowSource.joinedWork steps (check.eval T N) cost extra ≤
      (work rounds check exit fee).eval T N := by
  have H {x y : ℕ} {p q : Monomial} (hx : x ≤ p.eval T N) (hy : y ≤ q.eval T N) :
      x + y ≤ (p.plus q).eval T N :=
    (Nat.add_le_add hx hy).trans (Monomial.plus_eval p q hT hN)
  unfold work RowSource.joinedWork
  apply H
  · rw [Monomial.product_eval]
    exact Nat.mul_le_mul hr (H le_rfl hf)
  exact H hf (H le_rfl (H (H he hf) hf))

theorem calls_le (hT : 0 < T) (hN : 2 ≤ N) (hr : steps ≤ rounds.eval T N) :
    RowSource.joinedCalls steps (check.eval T N) ≤
      (calls rounds check).eval T N := by
  apply le_trans _ (Monomial.plus_eval _ _ hT hN)
  rw [Monomial.product_eval]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hr)
    ((Nat.add_le_add_left (show 1 ≤ (Monomial.mk 0 0).eval T N by simp [Monomial.eval]) _).trans
      (Monomial.plus_eval _ _ hT hN))

end Comparison

variable (t : Raised.Plan)

def rounds := (Iteration.width t.a).substitute (Raised.Late.domain t)

def lateTable : Rules :=
  let p := Raised.Late.domain t
  let base := Raised.Late.exits t
  {base with prices := ⟨Comparison.work (rounds t).asWork
      (Raised.comparisonWork t.a p t.rates)
      ((Stage.exitWork t.a t.rates.operation).substitute p.asWork) (t.fee.substitute p.asWork),
    Comparison.calls (rounds t) (Raised.comparisonCalls t.a p t.rates),base.prices.bits⟩}

/-- The mixed size allowance must be set before computing the table price. -/
noncomputable def compareRate := lateTable (Coverage.prepare t)

theorem comparison_installed (q : Rules) :
    lateTable (Coverage.plan t (compareRate t) q) = compareRate t := rfl

variable {d : ℕ} {j v : Internal d} {F : Frame v} {R : Frame j}
    (ord : ExceptionalOrder.{0} d t.a) (scope : R.Raised F (Raised.Late.domain t) t.depth)

include ord scope

theorem rounds_le :
    Iteration.count F.degree (F.markCount true) ≤ (rounds t).eval (Scales.mk d).P j.measure := by
  rw [rounds,Monomial.substitute_eval]
  exact (Iteration.count_le (F := F) ord).trans ((Iteration.width t.a).mono_size _ scope.measure)

theorem comparison_work (hd : 5 ≤ d) :
    RowSource.joinedWork (Iteration.count F.degree (F.markCount true))
      ((Raised.comparisonWork t.a (Raised.Late.domain t) t.rates).eval (Scales.mk d).F j.measure)
      ((Stage.exitWork t.a t.rates.operation).eval (Scales.mk d).F v.measure)
      (t.fee.eval (Scales.mk d).F v.measure) ≤ Raised.Late.work (lateTable t) j := by
  let p := Raised.Late.domain t
  have h2 : 2 ≤ (Scales.mk d).d := (by decide : 2 ≤ 5).trans hd
  have hm (r : Monomial) :
      r.eval (Scales.mk d).F v.measure ≤ (r.substitute p.asWork).eval (Scales.mk d).F j.measure := by
    rw [Monomial.substitute_eval]
    exact r.mono_size _ (scope.measure.trans (p.work_eval (sc := Scales.mk d) h2 _))
  exact Comparison.work_le (Scales.mk d).F_pos ((by decide : 2 ≤ 16).trans j.min_measure)
    ((rounds_le t ord scope).trans ((rounds t).work_eval (sc := Scales.mk d) h2 _))
    (hm _) (hm _)

theorem comparison_calls :
    RowSource.joinedCalls (Iteration.count F.degree (F.markCount true))
      ((Raised.comparisonCalls t.a (Raised.Late.domain t) t.rates).eval (Scales.mk d).P j.measure) ≤
        Raised.Late.calls (lateTable t) j :=
  Comparison.calls_le (Scales.mk d).P_pos ((by decide : 2 ≤ 16).trans j.min_measure)
    (rounds_le t ord scope)

end GI.Faithful.Ordinary.Frame.Quartic
