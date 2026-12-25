module

public import GITheory.Algebra.Finite.Cuts
public import Mathlib.RingTheory.SimpleRing.Basic

@[expose] public section

/-!
# One-sided ideals and their preserving algebras

Use the same linear coordinates for both sides. A right ideal is
stable under all right multiplications and has an algebra of left
multipliers. For a left ideal the two roles are exchanged.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Ideals

open Module

variable {F A B : Type*} [Field F] [Ring A] [Ring B] [Algebra F A] [Algebra F B]

inductive Hand
  | right
  | left
deriving DecidableEq

def act : Hand → A → A → A
  | .right, a, x => a * x
  | .left, a, x => x * a

variable (d : Hand) (I : Submodule F A)

def stable := ∀ x ∈ I, ∀ a : A, act d x a ∈ I

def preserve : Subalgebra F A where
  carrier := {a | ∀ x ∈ I, act d a x ∈ I}
  mul_mem' {a b} ha hb x hx := by
    cases d
    · change a * b * x ∈ I
      rw [mul_assoc]
      exact ha _ (hb _ hx)
    · change x * (a * b) ∈ I
      rw [← mul_assoc]
      exact hb _ (ha _ hx)
  add_mem' {a b} ha hb x hx := by
    cases d
    · rw [act,add_mul]
      exact I.add_mem (ha _ hx) (hb _ hx)
    · rw [act,mul_add]
      exact I.add_mem (ha _ hx) (hb _ hx)
  algebraMap_mem' c x hx := by
    cases d
    · rw [act,← Algebra.smul_def]
      exact I.smul_mem c hx
    · rw [act,← Algebra.commutes,← Algebra.smul_def]
      exact I.smul_mem c hx

theorem mem_preserve (a : A) : a ∈ preserve d I ↔ ∀ x ∈ I, act d a x ∈ I := Iff.rfl

theorem proper [IsSimpleRing A] (h : stable d I) (hne : I ≠ ⊥) (ht : I ≠ ⊤) :
    preserve d I ≠ ⊤ := by
  intro e
  have ha (a : A) : ∀ x ∈ I, act d a x ∈ I :=
    (mem_preserve d I a).mp (by rw [e]; trivial)
  let J := TwoSidedIdeal.mk' (I : Set A) I.zero_mem I.add_mem I.neg_mem
    (by
      intro x y hy
      cases d
      · exact ha _ _ hy
      · exact h _ hy _)
    (by
      intro x y hx
      cases d
      · exact h _ hx _
      · exact ha _ _ hx)
  have hm (x : A) : x ∈ J ↔ x ∈ I := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
  rcases eq_bot_or_eq_top J with hj | hj
  · apply hne
    apply bot_unique
    intro x hx
    have t := (hm x).mpr hx
    rw [hj,TwoSidedIdeal.mem_bot] at t
    rwa [Submodule.mem_bot]
  · apply ht
    exact top_unique fun x _ => (hm x).mp (hj.symm ▸ TwoSidedIdeal.mem_top A)

theorem prime [IsSimpleRing A] {x y : A} (h : ∀ a : A, x * a * y = 0) :
    x = 0 ∨ y = 0 := by
  by_cases hx : x = 0
  · exact Or.inl hx
  let J := TwoSidedIdeal.mk' {b : A | ∀ a, b * a * y = 0}
    (fun _ => by simp)
    (fun {b c} hb hc a => by rw [add_mul,add_mul,hb a,hc a,zero_add])
    (fun {b} hb a => by rw [neg_mul,neg_mul,hb a,neg_zero])
    (fun {b c} hc a => by rw [mul_assoc b c a,mul_assoc b (c*a) y,hc a,mul_zero])
    (fun {b c} hb a => by rw [mul_assoc b c a]; exact hb _)
  have hm (b : A) : b ∈ J ↔ ∀ a, b * a * y = 0 := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
  have t := (hm 1).mp (IsSimpleRing.one_mem_of_ne_zero_mem J hx ((hm x).mpr h))
  exact Or.inr (by simpa using t 1)

end GI.Auxiliary.SingleExponential.Components.Ideals
