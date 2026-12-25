module

public import Isomorphism.First.Link

@[expose] public section

/-!
# Pricing the first table with an independent intersection algorithm

The local table plan is fixed. Only the intersection charge varies,
with a single pair of exponents for all input degrees. Both the
substitution and the price use the list of executed requests with
multiplicities. The reply function may be any function at this stage.
-/

namespace GI.Graph.FirstPlans.Alternative

open GI.Bound GI.Tables GI.Faithful

def short (a : Monomial) (e : ℕ) : Monomial :=
  Monomial.plus ⟨0, 5 + e⟩ (a.substitute ⟨0, 2⟩)

def table (r : Rates) (a : Monomial) : Monomial :=
  r.mixed.work.plus (r.mixed.calls.asWork.product
    ((short a r.operation).substitute r.mixed.bits.asWork))

def work (r : Rates) (a : Monomial) : Monomial := (table r a).substitute ⟨0, 14⟩

theorem original_work (r : Rates) (p : Parameters) :
    work r p.faithfulWork = r.firstWork p := rfl

variable {d : ℕ} (a : Monomial) (g : Answers d) (charge : Faithful.Input d → ℕ)
    (hp : ∀ x, charge x ≤ Budget 1 a.param a.size x.degree d)

include hp

theorem short_cost {G : Type} [Group G] {s : ℕ} (R : Numbered d s G) (e : ℕ)
    (w : WreathRequest d G) :
    (w.plan R e).totalCost g charge ≤ (short a e).eval (Scales.mk d).F (w.measure R) := by
  let sc := Scales.mk d
  have hn : 2 ≤ w.measure R := le_trans (by decide) (w.min_measure R)
  simp only [WreathRequest.plan, Query.totalCost, Query.localCost, Query.requests,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  apply le_trans _ (Monomial.plus_eval _ _ sc.F_pos hn)
  apply Nat.add_le_add
  · change _ ≤ sc.F ^ 0 * w.measure R ^ (5 + e)
    rw [Nat.pow_zero, Nat.one_mul, Nat.pow_add]
    exact Nat.mul_le_mul_right _ (w.units_bound R)
  · have h := hp (w.input R)
    rw [budget_eq_eval] at h
    rw [Monomial.substitute_eval]
    apply le_trans h
    apply a.mono_size
    change _ ≤ sc.F ^ 0 * w.measure R ^ 2
    rw [Nat.pow_zero, Nat.one_mul]
    exact w.degree_le R

theorem first_cost {r : Rates} (hd : 5 ≤ d) (T : Reduction r d) (ht : T.Priced)
    (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst) :
    (w.firstPlan h hf T).totalCost g charge ≤
      Budget 1 (work r a).param (4 * (work r a).size) w.encode.length d := by
  let R := w.firstBase h hf
  let t := w.firstTable h hf
  have hb : (w.firstPlan h hf T).totalCost g charge ≤
      (table r a).eval (Scales.mk d).F (t.measure R) := by
    rw [Payload.firstPlan, Query.totalCost_substitute]
    exact Prices.total_work (show 2 ≤ d by omega) (le_trans (by decide) (t.min_measure R))
      (T.mixed R t hd ht _) _ (short a r.operation) fun q _ =>
        short_cost a g charge hp (addAuxiliary R q.val.extra) r.operation q.val.problem
  apply w.to_budget (a := work r a)
  apply hb.trans
  rw [work, Monomial.substitute_eval]
  apply Monomial.mono_size
  change _ ≤ (Scales.mk d).F ^ 0 * w.size ^ 14
  rw [Nat.pow_zero, Nat.one_mul]
  exact w.first_size h hf

end GI.Graph.FirstPlans.Alternative
