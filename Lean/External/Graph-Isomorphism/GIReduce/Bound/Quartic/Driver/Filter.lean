module

public import GIReduce.Bound.Quartic.Driver.Stage

@[expose] public section

/-!
# Pricing each direct exit and each recursive request

The price of an expansion is uniform over all replies. An accepted
proposal contributes exactly one recursive request. A rejected proposal
pays for the direct algorithm at its own degree.
-/

namespace GI.Quartic

open GI.Faithful

def directPower (p : Parameters) (e : ℕ) :=
  luksExponent ((p.fallback + 1) * 2) 0 * Quartic.Window.costPower e

def power (p : Parameters) (e : ℕ) := max (directPower p e) p.price.work.param

variable {d : ℕ} {p : Parameters}

theorem direct_fee (e : ℕ) (hd : 5 ≤ d) (x : Faithful.Input d)
    (hn : x.degree ≤ requestScale d ^ (p.fallback + 1)) :
    (Quartic.Window.solve e x).2 ≤ workScale d ^ power p e :=
  (Quartic.Window.direct_priced e x hd hn).trans
    (Nat.pow_le_pow_right (work_pos d) (le_max_left (directPower p e) _))

theorem handle_price (e : ℕ) (hd : 5 ≤ d) (x : Faithful.Input d)
    (hs : 1 < x.degree) (hp : requestScale d < x.degree + 2) (y : Proposal p x)
    (f : Children x) :
    ((handle e hd x y).requests f).length ≤ 1 ∧
    (handle e hd x y).localCost f ≤ workScale d ^ power p e ∧
    ∀ z ∈ (handle e hd x y).requests f,
      route (requestScale d) x.degree z.val.degree = .recurse := by
  unfold handle
  split
  · rename_i hy
    simp [hy]
  · rename_i hy
    have h := direct_fee (p := p) e hd y.val (rejected_limit hd hs hp y.property hy)
    simpa [Query.requests, Query.localCost] using h

namespace Expansion

variable (S : Expansion p d) (e : ℕ) (hd : 5 ≤ d) (h : S.Priced)

include h

theorem stepPrice : StepPrice (S.driver e hd) p.price.calls.param p.price.calls.size
    (power p e) (max p.price.work.size p.branch + 1) := by
  intro x f
  by_cases hp : x.degree + 2 ≤ requestScale d
  · rw [S.step_small e hd x hp]
    refine ⟨Nat.zero_le _, ?_, by simp [Query.requests]⟩
    have hfee := direct_fee (p := p) e hd x (small_limit (.inr hp) _ _)
    exact hfee.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  have hs : 1 < x.degree := by have := degree_le_request hd; omega
  have hlt := Nat.lt_of_not_ge hp
  let g := Query.induced (handle (p := p) e hd x) f
  have he := h x hs hlt g
  have hr (y : Proposal p x) := handle_price e hd x hs hlt y f
  have hw : workScale d ^ p.price.work.param ≤ workScale d ^ power p e :=
    Nat.pow_le_pow_right (work_pos d) (le_max_right _ _)
  rw [S.step_large e hd x hs hlt, Query.requests_substitute, Query.localCost_substitute]
  refine ⟨?_, ?_, ?_⟩
  · apply le_trans (Query.flatMap_length_le _ _ 1 (fun y _ => (hr y).1))
    rw [Nat.mul_one]
    exact he.2.1
  · apply Stage.large_price (i := p.price.calls.param) (j := p.price.calls.size)
      (k := p.price.work.size) hlt
    exact Nat.add_le_add (he.1.trans (Nat.mul_le_mul_right _ hw)) (le_trans
      (Query.map_sum_le _ _ _ (fun y _ => (hr y).2.1)) (Nat.mul_le_mul_right _ he.2.1))
  · intro z hz
    obtain ⟨y, _, hy⟩ := List.mem_flatMap.mp hz
    exact (hr y).2.2 z hy

theorem branches (x : Faithful.Input d) :
    ((S.driver e hd).solve x).tree.Branches (requestScale d)
      p.price.calls.param p.price.calls.size :=
  ((S.stepPrice e hd h).accounting x).1

theorem stack (x : Faithful.Input d) :
    ((S.driver e hd).solve x).tree.Branches (Scales.mk d).P 0 p.branch :=
  (S.stepPrice e hd h).stack hd x

theorem cost (x : Faithful.Input d) :
    ((S.driver e hd).solve x).tree.cost ≤ QuarticBudget 1 (power p e) p.b x.degree d :=
  (S.stepPrice e hd h).cost x

end Expansion
end GI.Quartic
