module

public import GIReduce.Bound.Enumeration.Stage
public import GIReduce.Bound.SingleExponential.Window.Price
public import GIReduce.Bound.SingleExponential.Accounting
public import GIReduce.Bound.SingleExponential.Prices

@[expose] public section

/-!
# The measured local fee and recursive work

Only visited requests need the sharpened candidate estimate. Filtering the
ordered trace keeps its multiplicities and charges each rejected item.
-/

noncomputable section

namespace GI.SingleExponential

open GI.Faithful
open GI.Enumeration (Expansion handle)
open GI.Quartic (Proposal Children Child)

def power (p : Parameters) (e : ℕ) :=
  max (GI.SingleExponential.Window.directExponent (p.fallback + 1) e) p.price.work.param

variable {d : ℕ} {p : Parameters}

theorem direct_fee (e : ℕ) (hd : 5 ≤ d) (x : Faithful.Input d)
    (hn : x.degree ≤ requestScale d ^ (p.fallback + 1)) :
    (GI.SingleExponential.Window.solve e x).2 ≤ workScale d ^ power p e :=
  (GI.SingleExponential.Window.direct_priced e x hd hn).trans
    (Nat.pow_le_pow_right (work_pos d) (le_max_left _ _))

theorem handle_price (e : ℕ) (hd : 5 ≤ d) (x : Faithful.Input d)
    (hs : 1 < x.degree) (hp : requestScale d < x.degree + 2) (y : Proposal p x)
    (hy : Candidate (Scales.mk d) p.domains.candidate.param p.domains.candidate.size
      x.degree y.val.degree) (f : Children x) :
    ((handle e x y).requests f).length ≤ 1 ∧
    (handle e x y).localCost f ≤ workScale d ^ power p e := by
  unfold handle
  split
  · simp
  · rename_i h
    have hf := direct_fee (p := p) e hd y.val (rejected_limit hs hp hy h)
    simpa [Query.requests, Query.localCost] using hf

namespace Expansion

def Priced (S : Expansion p d) : Prop :=
  ∀ (z : Faithful.Input d) (hs : 1 < z.degree) (hp : requestScale d < z.degree + 2)
    (f : GI.Quartic.Replies p z), Query.Within (fun y : Proposal p z => y.val.measure)
      f (S.expand z hs hp) (limits p.price d (z.degree + 2)) ∧
      ∀ y ∈ (S.expand z hs hp).requests f,
        Candidate (Scales.mk d) p.domains.candidate.param p.domains.candidate.size z.degree y.val.degree

variable (S : Expansion p d) (e : ℕ) (hd : 5 ≤ d) (h : Priced S)

include h

theorem stepPrice : StepPrice (S.driver e hd) p.price.calls.param p.price.calls.size
    (power p e) (max p.price.work.size p.branch + 1) := by
  intro x f
  by_cases hp : x.degree + 2 ≤ requestScale d
  · rw [S.step_small e hd x hp]
    refine ⟨Nat.zero_le _, ?_⟩
    have hfee := direct_fee (p := p) e hd x (((Nat.le_add_right x.degree 2).trans hp).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _))
    exact hfee.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  have hs : 1 < x.degree := by have := degree_le_request d; omega
  have hlt := Nat.lt_of_not_ge hp
  let g := Query.induced (handle (p := p) e x) f
  obtain ⟨he, hc⟩ := h x hs hlt g
  have hr (y : Proposal p x) (hy : y ∈ (S.expand x hs hlt).requests g) :=
    handle_price e hd x hs hlt y (hc y hy) f
  have hw : workScale d ^ p.price.work.param ≤ workScale d ^ power p e :=
    Nat.pow_le_pow_right (work_pos d) (le_max_right _ _)
  rw [S.step_large e hd x hs hlt, Query.requests_substitute, Query.localCost_substitute]
  constructor
  · apply le_trans (Query.flatMap_length_le _ _ 1 (fun y hy => (hr y hy).1))
    rw [Nat.mul_one]
    exact he.2.1
  · apply Stage.large_price (i := p.price.calls.param) (j := p.price.calls.size)
      (k := p.price.work.size) hlt
    exact Nat.add_le_add (he.1.trans (Nat.mul_le_mul_right _ hw)) (le_trans
      (Query.map_sum_le _ _ _ (fun y hy => (hr y hy).2)) (Nat.mul_le_mul_right _ he.2.1))

theorem branches (x : Faithful.Input d) :
    ((S.driver e hd).solve x).tree.Branches (requestScale d)
      p.price.calls.param p.price.calls.size :=
  ((stepPrice S e hd h).accounting x).1

theorem stack (x : Faithful.Input d) :
    ((S.driver e hd).solve x).tree.Branches (Scales.mk d).P 0 p.branch :=
  (stepPrice S e hd h).stack x

theorem cost (x : Faithful.Input d) :
    ((S.driver e hd).solve x).tree.cost ≤ SingleExponentialBudget 1 (power p e) p.b x.degree d :=
  (stepPrice S e hd h).cost x

end Expansion
end GI.SingleExponential
