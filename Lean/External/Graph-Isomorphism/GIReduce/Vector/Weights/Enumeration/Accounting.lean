module

public import GIReduce.Vector.Weights.Enumeration.Guide

@[expose] public section

/-!
# The actual ordinary request tree with a weighted cover

At a repeated occurrence of a recursive request, debit its entire
subtree again. Its price times the number of immediate children fits
in the available group potential and remaining width budget.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Vector.Enumeration.Guide

open GI.Selection GI.Primitive Module

variable {G P ι F : Type} {t : ℕ} [Group G] [DecidableEq ι] [Field F]
    (A : Guide ι P t) (z : State.{0} G P F A.W) (h : A.Matches z.N z.T)

include h

theorem bank : (z.N.degree+1)*z.bank ≤ 2^(State.factor*(A.weight+A.W.s.d)) := by
  have hD : A.W.D ≤ A.weight := A.size.ge.trans (omega_lower A.width)
  have hm := mass_le (z.N.width A.W.e) A.W.s (le_trans (by decide) A.W.hd)
    z.widths.positive (fun x => (z.widths.bounded x).trans A.W.scale)
  have hv := hm.trans (Nat.add_le_add_right (A.weight_le z h) _)
  exact (Nat.mul_le_mul_right _ (Nat.succ_le_succ z.size)).trans
    (root_estimate z.potential_bound hD hv)

variable [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] [Finite G]

theorem below (C : z.N.Cover) (hc : C = z.roster) (i : C.p.Index)
    (q : z.N.Vector C.p i) (v : z.N.Valid C.p i q) (a : z.N.Coefficients C.p i q) :
    ∃ y : State.{0} G P F A.W, y.N = z.N.child C.p i q v a ∧
      A.Matches y.N y.T ∧ z.branches * y.bank ≤ z.bank := by
  subst C
  exact ⟨z.descend i q v a,rfl,A.child_matches z h _ _ _ _ _,z.bank_step i q v a⟩

variable [Finite F] (ops : Operations.{0} P F)
    {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F) (ht : 0 < t)
    (hd : z.N.degree ≤ 2^t)

theorem inherited (w : BoundedNode.{0} G ι P F t)
    (hw : w ∈ A.rule.children ops e ht ⟨z.N,hd⟩) :
    ∃ y : State.{0} G P F A.W, y.N = w.val ∧ A.Matches y.N y.T ∧
      y.N.degree < z.N.degree ∧
      (A.rule.children ops e ht ⟨z.N,hd⟩).length * y.bank ≤ z.bank := by
  rw [CoverRule.children_eq] at hw
  obtain ⟨i,q,v,eq⟩ := A.rule.recipe.child_mem ops e ht _ w hw
  obtain ⟨y,hy,hm,hb⟩ := A.below z h _ (A.rule_eq z h) i q v (A.rule.recipe.basis _ _ i q v)
  exact ⟨y,hy.trans eq.symm,hm,hy ▸ z.N.decreases _ i,
    (Nat.mul_le_mul_right _ (children z e A.rule ops ht hd (A.rule_eq z h))).trans hb⟩

omit h in
theorem total (z : State.{0} G P F A.W) (h : A.Matches z.N z.T) (hd : z.N.degree ≤ 2^t) :
    A.rule.requests ops e ht ⟨z.N,hd⟩ ≤ (z.N.degree+1)*z.bank*A.room := by
  rw [CoverRule.accounting]
  let l := A.rule.children ops e ht ⟨z.N,hd⟩
  have hs : (l.map (A.rule.requests ops e ht)).sum ≤ z.N.degree*z.bank*A.room := by
    apply Tree.share
    intro a ha
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,hm,hy',hb⟩ := A.inherited z h ops e ht hd w hw
    have he : y.N.degree ≤ 2^t := hy'.le.trans hd
    have heq : w = ⟨y.N,he⟩ := Subtype.ext hy.symm
    rw [List.length_map,heq]
    refine (Nat.mul_le_mul_left _ (total y hm he)).trans ?_
    rw [← mul_assoc,← mul_assoc,mul_comm _ (y.N.degree+1),mul_assoc (y.N.degree+1)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hy' hb)
  rw [Nat.succ_mul,add_mul,add_comm _ (z.bank*A.room)]
  exact Nat.add_le_add
    ((work z e A.rule ops ht hd (A.rule_eq z h)).trans (Nat.le_mul_of_pos_left _ z.bank_pos)) hs
termination_by z.N.degree
decreasing_by exact hy'

omit h in
theorem requests {N : Node.{0} G ι P F t} (g : A.Good N) (hn : N.degree ≤ 2^t) :
    A.rule.requests ops e ht ⟨N,hn⟩ ≤ A.clock := by
  obtain ⟨T,hT⟩ := g.tracked
  let x : State.{0} G P F A.W := ⟨N,T,g.size,g.widths⟩
  rw [clock,pow_add]
  exact (A.total ops e ht x hT hn).trans (Nat.mul_le_mul_right _ (A.bank x hT))

end GI.Position.Batches.Mixed.Vector.Enumeration.Guide
