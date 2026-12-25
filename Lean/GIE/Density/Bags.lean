module

public import GIE.Density.Fork

@[expose] public section

/-! # Disjoint connected bags and their simple adjacency graph -/

noncomputable section
namespace GIE.Density

open Finset GIE.Flow GIE.Packing
open scoped Classical
variable {V : Type} {G : SimpleGraph V}
variable {A B C S T W U X Y Z : Finset V} {x y z : V} {h k m n d : ℕ}
variable [DecidableEq V]
variable {M N L : Finset (Finset V)}

def quotient (G : SimpleGraph V) : SimpleGraph (Finset V) where
  Adj A B := A ≠ B ∧ touches G A B
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.swap⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def Solid (G : SimpleGraph V) (A : Finset V) := ∀ x ∈ A, ∀ y ∈ A, Inside G A x y

structure Bags (G : SimpleGraph V) (U : Finset V) (M : Finset (Finset V)) : Prop where
  nonempty : ∀ A ∈ M, A.Nonempty
  sub : ∀ A ∈ M, A ⊆ U
  solid : ∀ A ∈ M, Solid G A
  apart : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B

omit [DecidableEq V] in
theorem Bags.restrict (w : Bags G U M) (s : L ⊆ M) : Bags G U L :=
  ⟨fun _ a => w.nonempty _ (s a),fun _ a => w.sub _ (s a),fun _ a => w.solid _ (s a),
    fun _ a _ b e => w.apart _ (s a) _ (s b) e⟩

omit [DecidableEq V] in
theorem Bags.unique (w : Bags G U M) (a : A ∈ M) (b : B ∈ M)
    (u : x ∈ A) (v : x ∈ B) : A = B :=
  Classical.byContradiction fun e => disjoint_left.mp (w.apart _ a _ b e) u v

theorem Solid.merge (s : Solid G A) (r : Solid G B) (e : touches G A B) : Solid G (A ∪ B) := by
  obtain ⟨x,u,y,v,f⟩ := e
  have h (z) (a : z ∈ A ∪ B) : Inside G (A ∪ B) z x := by
    rcases mem_union.mp a with p|p
    · exact (s _ p _ u).mono subset_union_left
    · exact ((r _ p _ v).mono subset_union_right).trans
        (.edge f.symm (mem_union_right _ v) (mem_union_left _ u))
  exact fun i a j b => (h i a).trans (h j b).symm

def atoms (S : Finset V) := S.image fun i => ({i} : Finset V)

theorem bags (G : SimpleGraph V) (S : Finset V) : Bags G S (atoms S) := by
  constructor
  · intro A a
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    exact singleton_nonempty i
  · intro A a
    obtain ⟨i,h,rfl⟩ := mem_image.mp a
    exact singleton_subset_iff.mpr h
  · intro A a
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    intro x u y v
    rw [mem_singleton.mp u,mem_singleton.mp v]
    exact .refl (mem_singleton_self _)
  · intro A a B b e
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    obtain ⟨j,_,rfl⟩ := mem_image.mp b
    exact disjoint_singleton_left.mpr fun w => e (by rw [mem_singleton.mp w])

theorem atoms_card (S : Finset V) : (atoms S).card = S.card :=
  card_image_of_injective S fun _ _ h => singleton_inj.mp h

theorem atoms_size (G : SimpleGraph V) (S : Finset V) :
    size (quotient G) (atoms S) = size G S := by
  have f : Function.Injective (fun x : V => ({x} : Finset V)) := fun _ _ h => singleton_inj.mp h
  have e (x y : V) : (quotient G).Adj {x} {y} ↔ G.Adj x y := by
    change ({x} : Finset V) ≠ {y} ∧ touches G {x} {y} ↔ _
    simp [touches]
    exact fun v => v.ne
  unfold size mass atoms
  rw [sum_image f.injOn]
  refine sum_congr rfl fun x _ => ?_
  unfold count
  rw [filter_image,card_image_of_injective _ f]
  exact congrArg card (filter_congr fun i _ => e x i)

end GIE.Density
