module

public import GIReduce.Bound.Ordinary.Enlarge.Solve

@[expose] public section

/-!
# Accounting on every trace of the common-top intersection

The local budget and diagonal work are independent of the replies.
Each restoration is charged at its actual multiplicity. The two
limits for a resolver may depend on the side and projected coset.
-/

namespace GI.Faithful.Linked.Presented.Side

open GI.Service

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} {x : Presented d m s k n G Q}
    (A B : x.Side)

open GI.Bound GI.Faithful.Ordinary

variable (u : Perm n) {j : Internal d} {F : Frame j} {a : ℕ} {c : Rules} {r : Tables.Rates}
    {p : Monomial} (T : Tables.Reduction r d)
    (H : (A.diagonal B).Limits F c r p a) (fee : ℕ)
    (resolve : ∀ q : A.Ticket B, Query (fun y : F.Request c => y.val.Reply) q.Reply)
    (f : ∀ y : F.Request c, y.val.Reply)

theorem visit_limit : (A.visits B u T H fee resolve f).length ≤ 2 :=
  (A.restore_price B fee (A.initial B u T H f) (A.simulate B resolve f)).2

theorem visit_cost :
    (A.solve B u T H fee resolve).localCost f ≤
    4 * fee + (A.expand B u T H).localCost f +
      ((A.visits B u T H fee resolve f).map (fun q => (resolve q).localCost f)).sum := by
  simp only [solve,Query.localCost,Query.localCost_bind,Query.localCost_substitute,Nat.add_zero]
  have h := (A.restore_price B fee (A.initial B u T H f) (A.simulate B resolve f)).1
  change fee + ((A.expand B u T H).localCost f + (
    ((A.restore B fee (A.initial B u T H f)).localCost (A.simulate B resolve f) +
      ((A.visits B u T H fee resolve f).map (fun q => (resolve q).localCost f)).sum)
        + fee)) ≤ _
  omega

theorem solve_price (hd : 5 ≤ d) (hp : T.Priced) {work calls : ℕ}
    (hr : ∀ q ∈ A.visits B u T H fee resolve f,
      (resolve q).localCost f ≤ work ∧ ((resolve q).requests f).length ≤ calls) :
    (A.solve B u T H fee resolve).localCost f ≤
      4 * fee + (Paired.work r p).eval (Scales.mk d).F j.measure + 2 * work ∧
    ((A.solve B u T H fee resolve).requests f).length ≤
      (Input.linkedCalls r p).eval (Scales.mk d).P j.measure + 2 * calls := by
  obtain ⟨hw,hc⟩ := A.expand_price B u T H f hd hp
  have hl := A.visit_limit B u T H fee resolve f
  constructor
  · apply (A.visit_cost B u T H fee resolve f).trans
    apply Nat.add_le_add (Nat.add_le_add_left hw _)
    exact (Query.map_sum_le _ _ work (fun q h => (hr q h).1)).trans (Nat.mul_le_mul_right _ hl)
  rw [A.solve_requests,List.length_append]
  exact Nat.add_le_add hc ((Query.flatMap_length_le _ _ calls (fun q h => (hr q h).2)).trans
    (Nat.mul_le_mul_right _ hl))

end GI.Faithful.Linked.Presented.Side
