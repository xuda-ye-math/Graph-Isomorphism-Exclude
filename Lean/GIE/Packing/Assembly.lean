module

public import GIE.Flow.Paths
public import GIE.Flow.Transfer

@[expose] public section

/-! # Disjoint connected supports reaching every required class -/

noncomputable section
namespace GIE.Packing

open Finset GIE.Flow
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
variable {A B C S T W X Y Z : Finset V} {x y z : V} {j k t : ℕ}
variable {D E F L M : Finset (Finset V)}

structure Fan (G : SimpleGraph V) (A W : Finset V) (D : Finset (Finset V))
    (x : V) (S : Finset V) : Prop where
  start : x ∈ S
  sub : S ⊆ W
  only : ∀ ⦃z⦄, z ∈ S → z ∈ A → z = x
  hit : ∀ C ∈ D, ∃ y ∈ C, Inside G S x y

def Supplies (G : SimpleGraph V) (A W : Finset V) (D : Finset (Finset V))
    (X : Finset V) : Prop :=
  ∃ f : V → Finset V, (∀ x ∈ X, Fan G A W D x (f x)) ∧
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (f x) (f y)

/-- Feasible root sets are kept as part of the construction. We need
the extension property only for sets produced by that construction. -/
def Scheme (G : SimpleGraph V) (A W : Finset V) (D : Finset (Finset V)) (t j : ℕ) : Prop :=
  ∃ f : Flow.Choice V, Flexible A t j f ∧ ∀ X, f X → Supplies G A W D X

theorem Scheme.mono (h : Scheme G A W D t j) (w : W ⊆ S) (e : j ≤ k) :
    Scheme G A S D t k := by
  obtain ⟨f,m,p⟩ := h
  refine ⟨f,⟨m.begin,m.sub,fun X a => (m.loss a).lift (Nat.mul_le_mul_right _ e)⟩,?_⟩
  intro X u
  obtain ⟨d,l,q⟩ := p X u
  exact ⟨d,fun x a => {l x a with sub := (l x a).sub.trans w},q⟩

theorem trivial (ht : t ≤ A.card) : Scheme G A A {A} t 1 := by
  refine ⟨fun X => X ⊆ A,⟨empty_subset _,fun _ h => h,?_⟩,?_⟩
  · intro X h
    rw [Nat.one_mul]
    apply (Loss.account (Z := X) ht).mono
    intro z hz
    obtain ⟨a,b⟩ := mem_bad.mp hz
    exact b.resolve_right (not_not.mpr (insert_subset a h))
  · intro X a
    refine ⟨fun x => {x},fun x b => ⟨mem_singleton_self _,singleton_subset_iff.mpr (a b),
      fun _ p _ => mem_singleton.mp p,?_⟩,fun _ _ _ _ e => disjoint_singleton_left.mpr
        (fun p => e (mem_singleton.mp p))⟩
    intro C e
    obtain rfl := mem_singleton.mp e
    exact ⟨x,a b,.refl (mem_singleton_self _)⟩

theorem Fan.paste (u : Fan G A W D x S) (v : Fan G A B E x T) :
    Fan G A (W ∪ B) (D ∪ E) x (S ∪ T) := by
  refine ⟨mem_union_left _ u.start,union_subset_union u.sub v.sub,?_,?_⟩
  · intro z hz a
    exact (mem_union.mp hz).elim (fun b => u.only b a) (fun b => v.only b a)
  · intro C e
    rcases mem_union.mp e with q|q
    · obtain ⟨y,a,p⟩ := u.hit _ q
      exact ⟨y,a,p.mono subset_union_left⟩
    · obtain ⟨y,a,p⟩ := v.hit _ q
      exact ⟨y,a,p.mono subset_union_right⟩

theorem Fan.cross (u : Fan G A W D x S) (v : Fan G A B E y T)
    (w : W ∩ B ⊆ A) (e : x ≠ y) : Disjoint S T := by
  refine disjoint_left.mpr fun z a b => e ?_
  have q := w (mem_inter.mpr ⟨u.sub a,v.sub b⟩)
  exact (u.only a q).symm.trans (v.only b q)

theorem Scheme.join (h : Scheme G A W D t j) (g : Scheme G A B E t k)
    (w : W ∩ B ⊆ A) : Scheme G A (W ∪ B) (D ∪ E) t (j+k) := by
  obtain ⟨f,m,p⟩ := h
  obtain ⟨a,n,q⟩ := g
  refine ⟨_,m.combine n,?_⟩
  rintro X ⟨b,c⟩
  obtain ⟨u,hu,du⟩ := p X b
  obtain ⟨v,hv,dv⟩ := q X c
  refine ⟨fun i => u i ∪ v i,fun i l => (hu i l).paste (hv i l),?_⟩
  intro x hx y hy e
  exact disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨du x hx y hy e,(hu x hx).cross (hv y hy) w e⟩,
     disjoint_union_right.mpr ⟨((hu y hy).cross (hv x hx) w e.symm).symm,dv x hx y hy e⟩⟩

end GIE.Packing
