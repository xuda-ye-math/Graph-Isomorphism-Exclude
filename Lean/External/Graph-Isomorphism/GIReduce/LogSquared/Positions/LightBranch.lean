module

public import GIReduce.LogSquared.Positions.LightDrop

@[expose] public section

/-!
# Counting child occurrences in the actual recursive dialogue
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.Position.Batches.Mixed GI.Tables Module
namespace LightTree
variable {G P ι F : Type} [Group G] [DecidableEq ι] [Field F]
    (w : ι → ℕ) (u : ℕ) (N : Node.{0} G ι P F (Chart.lightCap u))
open Chart GI.Position.BudgetTest

variable [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] [Finite G] [Finite F]
    (ops : Operations.{0} P F) {c e : ℕ} [Fact c.Prime] [Algebra (ZMod c) F]
    (basis : Basis (Fin e) (ZMod c) F)
    (z v : BoundedNode.{0} G ι P F (lightCap u))

def rule : CoverRule.{0} G ι P F (lightCap u) := cover w u

abbrev recipe : Recipe.{0} G ι P F (lightCap u) := CoverRule.recipe (rule w u)

abbrev nextNodes := (recipe w u).children ops basis (lightCap_pos u) z

theorem child_drop (h : Good w u z.val) (hv : v ∈ nextNodes w u ops basis z) :
    Good w u v.val ∧ potential w u v.val + expense w u z.val ≤ potential w u z.val := by
  obtain ⟨i,q,hq,he⟩ :=
    (recipe w u).child_mem ops basis (lightCap_pos u) z v hv
  have hd := ((recipe w u).smaller_degree ops basis (lightCap_pos u) z v hv).le.trans h.degree
  refine ⟨⟨h.positive,hd,?_⟩,?_⟩
  · rw [he]
    exact fun x => h.width x.val
  · rw [he]
    exact cut_drop w u z.val h _ ((cover w u z.val).p.atRow_mem i)

theorem child_count (h : Good w u z.val) :
    (nextNodes w u ops basis z).length + 1 ≤ 2^expense w u z.val := by
  let k := paid w u z.val
  let t := lightCap u
  let a := 4*k + t^2
  let cost := 6*(k+t) + (seedFee u - (2*t^2 + 6*t + 1))
  have hc : (nextNodes w u ops basis z).length ≤ 2^(2*a + cost) := by
    rw [pow_add,Nat.mul_comm 2 a,pow_mul]
    refine ((recipe w u).children_count ops basis (lightCap_pos u) z (m := 2^cost) ?_).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (cover_count w u z.val h.degree) 2))
    intro B hb
    have hs := (z.val.enlarge_size (seeds w u z.val) (present w u z.val)
      (fun J hj => (subset_layer w u z.val J hj).2) B hb).2
    have hp : takeCount w u z.val ≤ k := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    refine children_le (hs.trans (Nat.add_le_add_right hp _)) ?_
    have hf := row_fee ((Finset.card_le_univ B).trans h.degree)
    unfold t
    omega
  apply (Nat.add_le_add_right hc 1).trans
  apply (up _).trans
  have hf := row_fee (Nat.zero_le u)
  apply Nat.pow_le_pow_right (by decide)
  change 2*a + cost + 1 ≤ 14*k + seedFee u
  unfold a cost t
  omega

end LightTree

end Mixed
end GI.LogSquared.Positions
end

