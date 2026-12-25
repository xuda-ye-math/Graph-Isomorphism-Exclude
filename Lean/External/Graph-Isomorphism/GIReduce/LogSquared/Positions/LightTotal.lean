module

public import GIReduce.LogSquared.Positions.LightBranch

@[expose] public section

/-!
# A single exponential bound for every visit including duplicate children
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

abbrev totalVisits := (recipe w u).nodes ops basis (lightCap_pos u) z

theorem visits (h : Good w u z.val) :
    totalVisits w u ops basis z ≤ 2^potential w u z.val := by
  induction z using WellFounded.induction
      (measure (fun a : BoundedNode.{0} G ι P F (lightCap u) => a.val.degree)).wf with
  | h z ih =>
    let k := potential w u z.val - expense w u z.val
    let L := nextNodes w u ops basis z
    have hc : ∀ n ∈ L.attach.map (fun v => totalVisits w u ops basis v.val), n ≤ 2^k := by
      intro n hn
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hn
      obtain ⟨hg,hp⟩ := child_drop w u ops basis z v.val h v.property
      have hl := (recipe w u).smaller_degree ops basis (lightCap_pos u) z v.val v.property
      exact (ih v.val hl hg).trans (Nat.pow_le_pow_right (by decide) (Nat.le_sub_of_add_le hp))
    have hs := List.sum_le_length_nsmul _ _ hc
    rw [List.length_map,List.length_attach,smul_eq_mul] at hs
    unfold totalVisits Recipe.nodes
    rw [Recipe.total]
    by_cases he : L = []
    · change 1 + (L.attach.map (fun v => totalVisits w u ops basis v.val)).sum ≤ _
      rw [he]
      simp only [List.attach_nil,List.map_nil,List.sum_nil,Nat.add_zero]
      exact Nat.pow_pos (by decide)
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ he
    have hp := (child_drop w u ops basis z v h hv).2
    have hh := (Nat.le_add_left _ _).trans hp
    refine (Nat.add_le_add (show 1 ≤ 2^k from Nat.pow_pos (by decide)) hs).trans ?_
    rw [Nat.add_comm,← Nat.succ_mul]
    apply (Nat.mul_le_mul_right _ (child_count w u ops basis z h)).trans
    rw [← pow_add,Nat.add_sub_of_le hh]

theorem total_bound (h : Good w u z.val) :
    totalVisits w u ops basis z ≤ 2^((14+leafScale)*mass w u z.val + leafScale*u) :=
  (visits w u ops basis z h).trans (Nat.pow_le_pow_right (by decide) (potential_le w u z.val h))

end LightTree

end Mixed
end GI.LogSquared.Positions
end

