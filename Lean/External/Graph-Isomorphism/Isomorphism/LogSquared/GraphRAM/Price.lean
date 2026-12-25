module

public import Isomorphism.SingleExponential.Caller
public import GITheory.Bound.LogSquared.Arithmetic

@[expose] public section

/-! # Charging the first graph table at the squared-log scale -/

set_option autoImplicit false
namespace GI.LogSquared.GraphRAM
open GI.Bound GI.Faithful GI.Tables
open GI.Enumeration.Table (questionPrice tablePrice)

variable {d s a b : ℕ} {G : Type} [Group G]
    (e : ℕ) (R : Numbered d s G) (q : Question d G)

theorem question_fee :
    q.problem.units (addAuxiliary R q.extra) * q.measure R ^ e +
      LogSquaredBudget a b (q.problem.input (addAuxiliary R q.extra)).degree d ≤
      (questionPrice a b e).eval (Scales.mk d).P (q.measure R) := by
  let B := addAuxiliary R q.extra
  have hN : 2 ≤ q.measure R := (by decide : 2 ≤ 16).trans (q.problem.min_measure B)
  refine le_trans ?_ (Monomial.plus_eval _ _ (Scales.mk d).P_pos hN)
  apply Nat.add_le_add
  · change _ ≤ (Scales.mk d).P ^ 0 * q.measure R ^ (5 + e)
    rw [Nat.pow_zero, Nat.one_mul, Nat.pow_add]
    exact Nat.mul_le_mul_right _ (q.problem.units_bound B)
  · rw [LogSquaredBudget.scale]
    change _ ≤ (Scales.mk d).P ^ a * q.measure R ^ (2*b)
    rw [Nat.pow_mul (q.measure R)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (q.problem.degree_le B) _)

variable {r : Rates} (T : Reduction r d)
    (w : Graph.Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
    (g : ∀ x : Faithful.Input d, x.Reply)

abbrev tariff (a b d : ℕ) (x : Faithful.Input d) := LogSquaredBudget a b x.degree d

theorem resolve (q : w.FirstTask h hf r) :
    (w.firstResolve h hf r q).totalCost g (tariff a b d) ≤
      (questionPrice a b r.operation).eval (Scales.mk d).P (q.val.measure (w.firstBase h hf)) := by
  simp only [Graph.Payload.firstResolve, WreathRequest.plan, Query.totalCost,
    Query.localCost, Query.requests, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero]
  exact question_fee r.operation (w.firstBase h hf) q.val

/-- The upstream reduction already prices its work, calls and bits at the same
scale. Apply the estimate before weakening any of the three bounds. -/
theorem first_budget (ht : T.Priced) :
    let m := tablePrice r.localPrice a b r.operation
    (w.firstPlan h hf T).totalCost g (tariff a b d) ≤
      LogSquaredBudget m.param (4 * 14 * m.size) w.encode.length d := by
  intro m
  let R := w.firstBase h hf
  let t := w.firstTable h hf
  have hN : 2 ≤ t.measure R := le_trans (by decide) (t.min_measure R)
  rw [Graph.Payload.firstPlan, Query.totalCost_substitute, LogSquaredBudget.scale]
  apply le_trans (b := m.eval (Scales.mk d).P (t.measure R))
  · apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos hN)
    rw [Monomial.product_eval, Monomial.substitute_eval]
    exact Query.Within.totalCost (ht R t _) _ _ fun q hq =>
      (resolve (a := a) (b := b) w h hf g q).trans
        ((questionPrice a b r.operation).mono_size _ hq)
  rw [Monomial.eval, Nat.pow_mul (w.encode.length + 2), Nat.pow_mul (w.encode.length + 2)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    ((w.first_size h hf).trans (Nat.pow_le_pow_left w.raw_size _)) _)

end GI.LogSquared.GraphRAM
