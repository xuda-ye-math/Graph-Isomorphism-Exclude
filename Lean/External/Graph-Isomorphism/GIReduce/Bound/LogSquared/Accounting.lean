module

public import GIReduce.Bound.LogSquared.Dispatch
public import GITheory.Bound.LogSquared.Arithmetic

@[expose] public section

/-!
# Bounding a faithful dialogue without charging the parameter at every edge

Requests are counted on the actual trace, with multiplicity. A rejected
request is paid locally. A continuing request must pass the fourth-power
test and contributes exactly one child to the ordered tree.
-/

namespace GI.LogSquared
open GI.Faithful
open GI.Quartic (Proposal Replies)

variable {p : Parameters} {d a b m : ℕ} {S : Expansion p d}

def Expansion.Priced (S : Expansion p d) (a b m : ℕ) : Prop :=
  ∀ x hs hl (f : Replies p x),
    let trace := S.expand x hs hl
    trace.localCost f ≤ LogSquaredBudget a b x.degree d ∧
    (trace.requests f).length ≤ (x.degree+2)^m ∧
    ∀ y ∈ trace.requests f,
      Candidate d (exponent p.domains).param (exponent p.domains).size x.degree y.val.degree

variable (D : Direct (cutoff p.domains)) (hd : 1 < d)

theorem Expansion.Priced.short (h : S.Priced a b m) {x : Faithful.Input d}
    (hl : d < x.degree) (f : Replies p x) (y : Proposal p x)
    (hy : y ∈ (S.expand x (hd.trans hl) hl).requests f)
    (hf : ¬ y.val.degree^4 ≤ x.degree^3) : y.val.degree ≤ (d+2)^cutoff p.domains :=
  ((h x _ hl f).2.2 y hy).rejected hd hl hf

theorem handle_fee (x : Faithful.Input d) (hs : 1 < x.degree) (y : Proposal p x)
    (f : Children x) :
    ((handle D x hs y).requests f).length ≤ 1 ∧
    (handle D x hs y).localCost f ≤ scale d ^ D.fee := by
  unfold handle
  split <;> simp [Query.request,Query.requests,Query.localCost]

theorem Expansion.Priced.step (h : S.Priced a b m) (x : Faithful.Input d) (f : Children x) :
    (((S.driver D hd).step x).requests f).length ≤ (x.degree+2)^m ∧
    ((S.driver D hd).step x).localCost f ≤ LogSquaredBudget (a+D.fee) (b+m+1) x.degree d := by
  have fee : (x.degree+2)^m * scale d ^ D.fee ≤ LogSquaredBudget D.fee m x.degree d := by
    rw [LogSquaredBudget.scale,mul_comm]
  have total := LogSquaredBudget.sum (le_refl (LogSquaredBudget a b x.degree d)) fee
  rcases le_or_gt x.degree d with hs|hl
  · rw [S.small D x hd hs]
    refine ⟨Nat.zero_le _,?_⟩
    have he := Nat.le_mul_of_pos_left (scale d ^ D.fee)
      (Nat.pow_pos (by omega : 0 < x.degree+2) (n := m))
    simpa only [Query.localCost,add_zero] using he.trans ((Nat.le_add_left _ _).trans total)
  let g := Query.induced (handle D x (hd.trans hl)) f
  obtain ⟨hw,hc,_⟩ := h x (hd.trans hl) hl g
  rw [S.large D x hd hl,Query.requests_substitute,Query.localCost_substitute]
  constructor
  · refine (Query.flatMap_length_le _ _ 1 (fun y _ => (handle_fee D x _ y f).1)).trans ?_
    rw [mul_one]
    exact hc
  · exact (Nat.add_le_add hw ((Query.map_sum_le _ _ _ (fun y _ => (handle_fee D x _ y f).2)).trans
      (Nat.mul_le_mul_right _ hc))).trans total

theorem Expansion.Priced.tree (h : S.Priced a b m) (x : Faithful.Input d) :
    ((S.driver D hd).solve x).tree.Branches (frame d).sc.P 0 m ∧
    ((S.driver D hd).solve x).tree.Local (scale d ^ (a+D.fee)) (b+m+1) := by
  induction he : x.degree using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    have child (y : Child x) := ih y.val.degree
      (by rw [← he]; exact (frame d).child_lt y) y.val rfl
    obtain ⟨count,price⟩ := h.step D hd x ((S.driver D hd).service x)
    rw [LogSquaredBudget.scale] at price
    rw [Driver.solve_eq,Batch.finish,Tree.Branches,Tree.Local]
    constructor
    · refine ⟨by rw [List.length_map,pow_zero,one_mul]; exact count,fun i => ?_⟩
      rw [List.get_eq_getElem,List.getElem_map]
      refine ⟨?_,(child _).1⟩
      rw [Driver.degree_eq]
      exact (((S.driver D hd).step x).requests ((S.driver D hd).service x))[i.val]' (by simpa using i.isLt) |>.property
    · refine ⟨price,fun i => ?_⟩
      rw [List.get_eq_getElem,List.getElem_map]
      exact (child _).2

theorem Expansion.Priced.cost (h : S.Priced a b m) (x : Faithful.Input d) :
    ((S.driver D hd).solve x).tree.cost ≤
      LogSquaredBudget (a+D.fee) (b+m+1+1+4*(2*m)) x.degree d := by
  obtain ⟨hb,hl⟩ := h.tree D hd x
  rw [LogSquaredBudget.scale]
  have result := Tree.cost_le hb hl
  rw [Driver.degree_eq,zero_add] at result
  exact result

end GI.LogSquared
