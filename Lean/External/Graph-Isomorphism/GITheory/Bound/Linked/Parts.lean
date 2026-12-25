module

public import GITheory.Bound.Linked.Table
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# The two incident parts of a row

The left and right sides may have different partitions. Their part
indices live in a common domain, with disjoint tags when necessary.
An ambient top element transports both incidences.
-/

namespace GI.Faithful.Linked

structure Parts {Q I : Type*} [Group Q] (ρ : RightAction Q I) (P : Type*) where
  action : RightAction Q P
  left : I → P
  right : I → P
  left_eq : ∀ i q, left (ρ.act i q) = action.act (left i) q
  right_eq : ∀ i q, right (ρ.act i q) = action.act (right i) q

namespace Parts

variable {Q I P : Type*} [Group Q] {ρ : RightAction Q I} (A : Parts ρ P)

def meets (p : P) (i : I) : Prop := p = A.left i ∨ p = A.right i

def adjacent (i j : I) : Prop := ∃ p, A.meets p i ∧ A.meets p j

theorem self (i : I) : A.adjacent i i := ⟨A.left i,Or.inl rfl,Or.inl rfl⟩

theorem symm {i j : I} (h : A.adjacent i j) : A.adjacent j i :=
  h.imp fun _ hh => hh.symm

theorem meets_move (p : P) (i : I) (q : Q) :
    A.meets (A.action.act p q) (ρ.act i q) ↔ A.meets p i := by
  have h (x : P) : A.action.act p q = A.action.act x q ↔ p = x :=
    (A.action.actEquiv q).injective.eq_iff
  rw [meets,meets,A.left_eq,A.right_eq,h,h]

theorem adjacent_move (i j : I) (q : Q) :
    A.adjacent (ρ.act i q) (ρ.act j q) ↔ A.adjacent i j := by
  constructor
  · rintro ⟨p,h,h'⟩
    obtain ⟨u,rfl⟩ := (A.action.actEquiv q).surjective p
    exact ⟨u,(A.meets_move _ _ _).mp h,(A.meets_move _ _ _).mp h'⟩
  rintro ⟨p,h,h'⟩
  exact ⟨_,(A.meets_move _ _ _).mpr h,(A.meets_move _ _ _).mpr h'⟩

variable [DecidableEq P]

def touch (s : Finset I) : Finset P := (s.image A.left) ∪ (s.image A.right)

theorem mem_touch (s : Finset I) (p : P) :
    p ∈ A.touch s ↔ ∃ i ∈ s, A.meets p i := by
  rw [touch,Finset.mem_union,Finset.mem_image,Finset.mem_image]
  constructor
  · rintro (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
    · exact ⟨i,hi,Or.inl rfl⟩
    exact ⟨i,hi,Or.inr rfl⟩
  rintro ⟨i,hi,(rfl | rfl)⟩
  · exact Or.inl ⟨i,hi,rfl⟩
  exact Or.inr ⟨i,hi,rfl⟩

variable [Fintype I]

def expand (s : Finset I) : Finset I :=
  Finset.univ.filter fun i => A.left i ∈ A.touch s ∨ A.right i ∈ A.touch s

theorem mem_expand (s : Finset I) (i : I) :
    i ∈ A.expand s ↔ ∃ j ∈ s, A.adjacent i j := by
  simp only [expand,Finset.mem_filter,Finset.mem_univ,true_and,A.mem_touch]
  constructor
  · rintro (⟨j,hj,h⟩ | ⟨j,hj,h⟩)
    · exact ⟨j,hj,_,Or.inl rfl,h⟩
    exact ⟨j,hj,_,Or.inr rfl,h⟩
  rintro ⟨j,hj,p,h,h'⟩
  rcases h with rfl | rfl
  · exact Or.inl ⟨j,hj,h'⟩
  exact Or.inr ⟨j,hj,h'⟩

theorem grows (s : Finset I) : s ⊆ A.expand s :=
  fun i hi => (A.mem_expand _ _).mpr ⟨i,hi,A.self i⟩

theorem expand_mono {s t : Finset I} (h : s ⊆ t) : A.expand s ⊆ A.expand t := by
  intro i hi
  obtain ⟨j,hj,hij⟩ := (A.mem_expand _ _).mp hi
  exact (A.mem_expand _ _).mpr ⟨j,h hj,hij⟩

end Parts
end GI.Faithful.Linked
