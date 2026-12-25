module

public import GITheory.Auxiliary.SingleExponential.Components.Ideals.Match

@[expose] public section

/-!
# Constructing one-sided identities

Adjoin one more vector by correcting the current operator on its
residual. The correction vanishes on every vector already fixed.
This proves consistency of the linear system used to recover the
projector on the supplied ideal basis.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Ideals

open Module

variable {F A B : Type*} [Field F] [Ring A] [Ring B] [Algebra F A] [Algebra F B]

variable (d : Hand) (I : Submodule F A)

theorem act_assoc (x y z : A) : act d (act d x y) z = act d x (act d y z) := by
  cases d
  · exact mul_assoc x y z
  · exact (mul_assoc z y x).symm

theorem act_add (x y z : A) : act d (x+y) z = act d x z + act d y z := by
  cases d
  · exact add_mul x y z
  · exact mul_add z x y

theorem act_diff (e x : A) : act d (1-e) x = x - act d e x := by
  cases d
  · rw [act,sub_mul,one_mul,act]
  · rw [act,mul_sub,mul_one,act]

theorem act_zero (a : A) : act d a 0 = 0 := by cases d <;> simp [act]

theorem act_one (x : A) : act d 1 x = x := by cases d <;> simp [act]

theorem act_inner [IsSemisimpleRing A] (x : A) : ∃ y, act d (act d x y) x = x := by
  obtain ⟨y,h⟩ := GI.FiniteAlgebra.inner_inverse x
  refine ⟨y,?_⟩
  cases d
  · exact h
  · exact (mul_assoc x y x).symm.trans h

variable [IsSemisimpleRing A] (h : stable d I)
include h

theorem partial_identity (l : List I) : ∃ e ∈ I, ∀ x ∈ l, act d e x.val = x.val := by
  induction l with
  | nil => exact ⟨0,I.zero_mem,by simp⟩
  | cons x l ih =>
    obtain ⟨e,he,hl⟩ := ih
    let r := x.val - act d e x.val
    have hr : r ∈ I := I.sub_mem x.property (h e he _)
    obtain ⟨a,ha⟩ := act_inner d r
    refine ⟨e + act d (act d r a) (1-e),I.add_mem he (h _ (h _ hr _) _),?_⟩
    intro y hy
    rw [act_add,act_assoc,act_diff]
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [ha,add_sub_cancel]
    · rw [hl y hy,sub_self,act_zero,add_zero]

theorem identity [Finite A] : ∃ e ∈ I, ∀ x ∈ I, act d e x = x := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨e,he,u⟩ := partial_identity d I h Finset.univ.toList
  exact ⟨e,he,fun x hx => u ⟨x,hx⟩ (by simp)⟩

omit [IsSemisimpleRing A] in
theorem fixed_eq {e : A} (he : e ∈ I) (u : ∀ x ∈ I, act d e x = x) :
    fixed F d e = I := by
  ext x
  rw [mem_fixed]
  exact ⟨fun e' => e' ▸ h _ he x,fun hx => u x hx⟩

end GI.Auxiliary.SingleExponential.Components.Ideals
