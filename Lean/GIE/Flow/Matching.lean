module

public import GIE.Flow.Tight
public import Mathlib.Logic.Relation

@[expose] public section

/-! # Disjoint paths from a matching with prescribed unmatched rows and columns -/

noncomputable section
namespace GIE.Flow

open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
variable {R : V → V → Prop} {X Y S T P Q : Finset V} {u v x y : V}

structure Matching (R : V → V → Prop) (X Y : Finset V) where
  next : V → V
  avoids : ∀ x ∉ Y, next x ∉ X
  legal : ∀ x ∉ Y, next x = x ∨ R x (next x)
  unique : ∀ x ∉ Y, ∀ y ∉ Y, next x = next y → x = y

theorem Link.matching (h : Link R X Y) : Nonempty (Matching R X Y) := by
  let row (x : {v // v ∉ Y}) := near R {x.val} \ X
  have hall : ∀ s : Finset {v // v ∉ Y}, s.card ≤ (s.biUnion row).card := by
    intro s
    let a := s.image Subtype.val
    have d : Disjoint a Y := by
      apply disjoint_left.mpr
      intro x hx
      obtain ⟨z,_,rfl⟩ := mem_image.mp hx
      exact z.property
    rw [← card_image_of_injective s Subtype.val_injective]
    refine (h.hall a d).trans (card_le_card ?_)
    intro y hy
    obtain ⟨u,v⟩ := mem_sdiff.mp hy
    rcases mem_near.mp u with t | ⟨x,hx,e⟩
    · obtain ⟨z,k,rfl⟩ := mem_image.mp t
      exact mem_biUnion.mpr ⟨z,k,mem_sdiff.mpr ⟨self_near (mem_singleton_self _),v⟩⟩
    · obtain ⟨z,k,rfl⟩ := mem_image.mp hx
      exact mem_biUnion.mpr ⟨z,k,mem_sdiff.mpr
        ⟨mem_near.mpr (.inr ⟨_,mem_singleton_self _,e⟩),v⟩⟩
  obtain ⟨f,j,g⟩ := (all_card_le_biUnion_card_iff_existsInjective' row).mp hall
  refine ⟨⟨fun x => if e : x ∉ Y then f ⟨x,e⟩ else x,?_,?_,?_⟩⟩
  · intro x e
    rw [dite_eq_left e]
    exact (mem_sdiff.mp (g ⟨x,e⟩)).2
  · intro x e
    rw [dite_eq_left e]
    simpa [row] using (mem_sdiff.mp (g ⟨x,e⟩)).1
  · intro x e y d c
    rw [dite_eq_left e,dite_eq_left d] at c
    exact congrArg Subtype.val (j c)

namespace Matching

variable (m : Matching R X Y)

def step (x y : V) := x ∉ Y ∧ m.next x = y

abbrev reaches := Relation.ReflTransGen m.step

omit [Fintype V] [DecidableEq V] in
theorem source (a : m.reaches x y) (hy : y ∈ X) : y = x := by
  rcases a.cases_tail with e | ⟨z,_,h,rfl⟩
  · exact e
  · exact (m.avoids z h hy).elim

omit [Fintype V] [DecidableEq V] in
theorem separate (hx : x ∈ X) (hy : y ∈ X) (p : m.reaches x v)
    (q : m.reaches y v) : x = y := by
  induction p with
  | refl => exact m.source q hx
  | @tail z v _ a ih =>
    rcases q.cases_tail with rfl | ⟨u,c,b,e⟩
    · exact (m.avoids _ a.1 (a.2.symm ▸ hy)).elim
    · have l := m.unique u b z a.1 (e.trans a.2.symm)
      exact ih (l ▸ c)

theorem arrives (hx : x ∈ X) : ∃ y ∈ Y, m.reaches x y := by
  let B := univ.filter (m.reaches x)
  have a : x ∈ B := mem_filter.mpr ⟨mem_univ _,.refl⟩
  by_contra! h
  have d (y) (hy : y ∈ B) : y ∉ Y := fun i => h y i (mem_filter.mp hy).2
  have f : Set.InjOn m.next B := fun i u j v => m.unique _ (d i u) _ (d j v)
  have c : B.image m.next ⊆ B.erase x := by
    intro y h
    obtain ⟨z,k,rfl⟩ := mem_image.mp h
    refine mem_erase.mpr ⟨fun e => m.avoids _ (d z k) (e.symm ▸ hx),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    exact ((mem_filter.mp k).2).tail ⟨d z k,rfl⟩
  have s := card_le_card c
  rw [card_image_of_injOn f] at s
  exact (card_erase_lt_of_mem a).not_ge s

end Matching

end GIE.Flow
