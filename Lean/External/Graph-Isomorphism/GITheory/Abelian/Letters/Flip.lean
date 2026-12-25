module

public import GITheory.Abelian.Letters.Blocks

@[expose] public section

/-!
# Reversing any subset of a moving support
-/

namespace GI.Abelian.Letters

open Module

variable {R : Type*} [Ring R]

theorem Marked.left {a u : Rˣ} {x : R} {s : Sign} (h : Marked a x s)
    (hu : Commute (a : R) (u : R)) : Marked a ((u : R)*x) s := by
  have hm (h : ∃ y, x = ((a : R)^2 - 1)*y) : ∃ y, (u : R)*x = ((a : R)^2 - 1)*y := by
    obtain ⟨y,rfl⟩ := h
    refine ⟨u*y,?_⟩
    rw [← mul_assoc,((hu.pow_left 2).sub_left (Commute.one_left _)).symm.eq,mul_assoc]
  cases s
  · refine ⟨?_,hu.mul_right h.2⟩
    rw [← mul_assoc,(hu.pow_left 2).eq,mul_assoc,h.1]
  · exact ⟨hm h.1,hu.mul_right h.2⟩
  · refine ⟨hm h.1,?_⟩
    rw [← mul_assoc,hu.eq,mul_assoc,h.2,mul_assoc]

theorem Marked.flip {a u : Rˣ} {x : R} (h : Marked a x .plain)
    (hu : (a : R) * (u : R) = (u : R) * (↑a⁻¹ : R)) :
    Marked a ((u : R)*x) .reverse := by
  refine ⟨?_,?_⟩
  · obtain ⟨y,rfl⟩ := h.1
    refine ⟨-((u : R)*((a : R)^2*y)),?_⟩
    have he : (a : R)*((u : R)*(a : R)) = (u : R) := by
      rw [← mul_assoc,hu,mul_assoc,Units.inv_mul,mul_one]
    have h₂ : (a : R)^2*((u : R)*(a : R)^2) = (u : R) := by
      rw [sq,← mul_assoc (u : R),mul_assoc,← mul_assoc (a : R) ((u : R)*(a : R)),he,he]
    rw [sub_mul,one_mul,mul_sub,sub_mul,one_mul,sub_neg_eq_add,mul_neg,
      ← mul_assoc (u : R),← mul_assoc,h₂,neg_add_eq_sub]
  · rw [← mul_assoc,hu,mul_assoc,h.2.units_inv_left.eq,mul_assoc]

namespace Blocks

variable {J : Type*} [DecidableEq J] (B : Blocks J R)

def signed (s t : Finset J) (i : J) : Sign :=
  if i ∈ t then .reverse else if i ∈ s then .plain else .idle

theorem exists_signed {s : Finset J} (hs : B.Maximal s) (t : Finset J) (ht : t ⊆ s) :
    ∃ x : R, x ≠ 0 ∧ ∀ i, Marked (B.a i) x (signed s t i) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨B.op s,hs.nonzero,fun i => by simpa [signed] using B.marked_op hs i⟩
  | @insert j t hj ih =>
    obtain ⟨x,hx,he⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) ht)
    refine ⟨B.u j*x,?_,?_⟩
    · intro h
      exact hx ((B.u j).mul_right_inj.mp (by rw [mul_zero,h]))
    · intro i
      by_cases hi : i = j
      · subst i
        have hm : Marked (B.a j) x .plain := by
          simpa only [signed,ite_eq_right hj,ite_eq_left (ht (Finset.mem_insert_self j t))] using he j
        rw [signed,ite_eq_left (Finset.mem_insert_self j t)]
        exact hm.flip (B.reverse j)
      · rw [show signed s (insert j t) i = signed s t i by simp [signed,hi]]
        exact (he i).left (B.disjoint i j hi)

end Blocks
end GI.Abelian.Letters
