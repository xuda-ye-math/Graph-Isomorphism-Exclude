module

public import GIReduce.LogSquared.Positions.TreeLedger

@[expose] public section

/-!
# Charging every child of one ordered frame comparison
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace FrameTree
variable {G I X : Type} [Group G] [DecidableEq I] [Fintype I] {A : Named G I}

namespace Plan
variable {P : Plan A X} (h : P.Valid)

include h in
theorem charge {x : X} {q : Ticket A × List X} (hq : q ∈ P.calls x) :
    (q.2.map P.weight).sum ≤ 5 * P.weight x := by
  have hs := (batch h hq).1
  let J := P.active x \ q.1.1
  have he : (∑ i ∈ q.1.1, P.c i) + P.exponent J = P.exponent (P.active x) := by
    have hd := Finset.sum_sdiff hs (f := P.c)
    unfold exponent J
    omega
  have hm : q.2.map P.weight = q.2.map (fun y => P.dim y ^ 2 * 2^P.exponent J) := by
    apply List.map_congr_left
    intro y hy
    rw [weight,h.delete x q hq y hy]
  rw [hm,List.sum_map_mul_right]
  refine (Nat.mul_le_mul_right _ (h.squares x q hq)).trans_eq ?_
  rw [Nat.mul_assoc,← pow_add,he,weight,Nat.mul_assoc]

variable [∀ i, Finite (A.E i)] {r : ℕ} (hw : ∀ i, A.width i ≤ r)
    (hk : Fintype.card I + 1 ≤ 2^r)

include h hw hk in
theorem branch (x : X) :
    (P.children x |>.map P.weight).sum ≤ 2^(pairBits r P.t P.extra + 3) * P.weight x := by
  have hl := (h.issued x).length_le.trans (pair_count P.u P.roster _ _ _ _ hw hk)
  rw [List.length_map] at hl
  have hm (l : List (Ticket A × List X)) (hs : l ⊆ P.calls x) :
      ((l.flatMap Prod.snd).map P.weight).sum ≤ l.length * (5 * P.weight x) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add (ih (fun _ hq => hs (List.mem_cons_of_mem _ hq)))
        (charge h (hs List.mem_cons_self))
  refine (hm _ (List.Subset.refl _)).trans ?_
  rw [pow_add,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hl (by decide))

end Plan

end FrameTree

end Mixed
end GI.LogSquared.Positions
end

