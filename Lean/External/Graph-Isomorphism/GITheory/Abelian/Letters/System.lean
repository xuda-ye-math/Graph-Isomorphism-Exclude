module

public import GITheory.Abelian.Letters.Reversal
public import GITheory.Abelian.Letters.Slots

@[expose] public section

/-!
# Lifting whole systems of disjoint reversible cycles
-/

namespace GI.Abelian.Letters

structure System (J Q : Type*) [Group Q] (n : ℕ) where
  cycle : J → Q
  flip : J → Q
  order : ∀ i, cycle i ^ n = 1
  involution : ∀ i, flip i ^ 2 = 1
  reverse : ∀ i, MulAut.conj (flip i) (cycle i) = (cycle i)⁻¹
  pair : ∀ i j, i ≠ j → Commute (cycle i) (cycle j)
  mixed : ∀ i j, i ≠ j → Commute (cycle i) (flip j)
  flips : ∀ i j, i ≠ j → Commute (flip i) (flip j)

namespace System

variable {J H Q R : Type*} [Group H] [Group Q] [Ring R] {n : ℕ} (D : System J Q n)

def Implemented (f : Equiv.Perm J) : Prop :=
  ∃ x : Q, (∀ j, MulAut.conj x (D.cycle j) = D.cycle (f j)) ∧
    (∀ j, MulAut.conj x (D.flip j) = D.flip (f j))

variable (L : Lift H Q R)

def blocks : Blocks J R where
  a i := L.pair (D.cycle i) (D.flip i)
  u i := L.unit (D.flip i)
  pairwise i j := by
    by_cases h : i = j
    · subst j; exact Commute.refl _
    exact congrArg Units.val (L.pair_commute (D.pair i j h) (D.mixed i j h)
      (D.mixed j i (Ne.symm h)).symm (D.flips i j h)).eq
  disjoint i j h := congrArg Units.val
    (L.commutes (D.mixed i j h).symm (D.flips j i (Ne.symm h))).symm.eq
  reverse i := congrArg Units.val (L.pair_reverse (D.involution i) (D.cycle i))

theorem blocks_order (i : J) : (D.blocks L).a i ^ n = 1 :=
  L.pair_pow (D.order i) (D.reverse i)

theorem blocks_implemented {f : Equiv.Perm J} (h : D.Implemented f) :
    (D.blocks L).Implemented f := by
  obtain ⟨x,hx,hy⟩ := h
  refine ⟨L.unit x,fun j => ?_⟩
  have he := L.conjugate (L.rep x) (D.cycle j) (D.flip j)
  rw [L.section_eq,hx,hy,MulAut.conj_apply] at he
  exact congrArg Units.val (mul_inv_eq_iff_eq_mul.mp he)

end System
end GI.Abelian.Letters
