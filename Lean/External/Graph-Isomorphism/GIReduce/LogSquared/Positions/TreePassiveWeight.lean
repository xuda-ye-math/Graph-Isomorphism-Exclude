module

public import GIReduce.LogSquared.Positions.TreePassiveRouted

@[expose] public section

/-!
# Pay each child using the removed batch of that very request
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open FrameTree FrameTree.Levels
variable {I J G : Type} [Fintype I] [DecidableEq I] [Group G] {A : Named G I}
    (batch : J → Finset I) (dim : J → ℕ) (m c₀ : ℕ) (c w : I → ℕ)
    (hw : ∀ i, 2*w i ≤ c i)

def mass (m c₀ : ℕ) (c : I → ℕ) (J : Finset I) := m^2 * 2^(c₀ + ∑ i ∈ J, c i)

def childCost (j : J) := mass (dim j) c₀ c (Finset.univ \ batch j)

def Billed (q : Ticket A × List J) :=
  squares (q.2.map dim) ≤ ticketPrice A w m q.1 ∧
    ∀ j ∈ q.2, dim j ≤ m ∧ batch j = q.1.1

include hw in
theorem pay_one (q : Ticket A × List J) (h : Billed batch dim m w q) :
    (q.2.map (childCost batch dim c₀ c)).sum ≤ 5 * mass m c₀ c Finset.univ := by
  let B := q.1.1
  let a := c₀ + ∑ i ∈ Finset.univ \ B, c i
  have he : (∑ i ∈ B, 2*w i) + a ≤ c₀ + ∑ i, c i := by
    have hs := Finset.sum_sdiff (Finset.subset_univ B) (f := c)
    have hi := Finset.sum_le_sum (s := B) (fun i _ => hw i)
    unfold a
    omega
  have hm : q.2.map (childCost batch dim c₀ c) =
      (q.2.map dim).map (fun n => n^2 * 2^a) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    rw [childCost,(h.2 j hj).2]
    rfl
  rw [hm,List.sum_map_mul_right]
  refine (Nat.mul_le_mul_right _ h.1).trans ?_
  unfold ticketPrice mass
  rw [Nat.mul_assoc,← pow_add,← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)

include hw in
theorem pay_list (l : List (Ticket A × List J)) (h : ∀ q ∈ l, Billed batch dim m w q) :
    ((l.flatMap Prod.snd).map (childCost batch dim c₀ c)).sum ≤
      l.length * (5 * mass m c₀ c Finset.univ) := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun _ hq => h _ (List.mem_cons_of_mem _ hq)))
      (pay_one batch dim m c₀ c w hw q (h q List.mem_cons_self))

end Passive

end Mixed
end GI.LogSquared.Positions
end

