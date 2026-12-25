module

public import GIE.Drawing.Bound
public import GIE.Flow.Complete

@[expose] public section

/-! # Disjoint arm interiors from a Hall linkage to free exits -/

noncomputable section
namespace GIE.Drawing

open Finset GIE.Flow GIE.Density
open scoped Classical
variable {V I : Type} {G : SimpleGraph V} {X : Finset V} {E : Finset I}
variable {l r : I → V} {T : I → Finset V} {h : ℕ}

variable [DecidableEq V] {S : Finset V} {x y z : V}

def Arm (G : SimpleGraph V) (x z : V) (S : Finset V) :=
  Inside G (insert x (insert z S)) x z

theorem Arm.route (p : Arm G x y S) : ∃ w : G.Walk x y,
    ∀ z ∈ w.support, z = x ∨ z = y ∨ z ∈ S := by
  simpa only [Arm,Inside,mem_insert] using p

theorem Arm.join {U : Finset V} (a : Arm G x z S) (b : Arm G y z U) :
    Arm G x y (insert z (S ∪ U)) := by
  unfold Arm at *
  apply Inside.trans (a.mono _) (b.symm.mono _)
  · intro v m
    simp only [mem_insert,mem_union] at m ⊢
    tauto
  · intro v m
    simp only [mem_insert,mem_union] at m ⊢
    tauto

structure Arms (G : SimpleGraph V) (A X Z : Finset V) (b : V → V) (f : V → Finset V) :
    Prop where
  base : ∀ z ∈ X, b z ∈ A
  sub : ∀ z ∈ X, f z ⊆ Z
  avoid : ∀ z ∈ X, Disjoint (f z) X
  apart : ∀ z ∈ X, ∀ w ∈ X, z ≠ w → Disjoint (f z) (f w)
  path : ∀ z ∈ X, Arm G (b z) z (f z)

variable [Fintype V] {R : V → V → Prop} {Z A Q : Finset V}

theorem arms (m : Routable R Q X) (into : ∀ ⦃x y⦄, R x y → y ∈ Z ∧ G.Adj x y)
    (ex : ∀ z ∈ Q, ∃ a ∈ A, G.Adj a z) :
    ∃ b f, Arms G A X Z b f := by
  obtain ⟨Y,q,l⟩ := m
  obtain ⟨r⟩ := l.matching
  let f (z : V) := (r.trail z).erase z
  have h (z : V) : ∃ a, z ∈ X → a ∈ A ∧ Arm G a z (f z) := by
    by_cases t : z ∈ X
    · obtain ⟨y,b,c⟩ := r.arrives t
      obtain ⟨x,u,e⟩ := ex _ (q b)
      have p := r.inside (fun _ _ d => (into d).2) (r.mem.mpr c)
      have g : r.trail z ⊆ insert x (insert z (f z)) :=
        fun _ a => mem_insert_of_mem (by rw [show f z = _ from rfl,insert_erase r.start]; exact a)
      exact ⟨x,fun _ => ⟨u,(Inside.edge e (mem_insert_self ..) (g p.right)).trans
        (p.symm.mono g)⟩⟩
    · exact ⟨z,fun e => (t e).elim⟩
  choose b hb using h
  refine ⟨b,f,fun _ t => (hb _ t).1,?_,?_,?_,fun _ t => (hb _ t).2⟩
  · intro z _ x l
    obtain ⟨w,a⟩ := mem_erase.mp l
    have u := r.along (mem_insert_self z Z) (fun _ _ d => mem_insert_of_mem (into d).1) a
    exact (mem_insert.mp u).resolve_left w
  · intro z _
    refine disjoint_left.mpr ?_
    intro x l b
    obtain ⟨w,a⟩ := mem_erase.mp l
    exact w (r.source (r.mem.mp a) b)
  · exact fun _ t _ u e => (r.disjoint t u e).mono (erase_subset _ _) (erase_subset _ _)

end GIE.Drawing
