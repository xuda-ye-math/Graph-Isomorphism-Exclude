module

public import GIE.Density.Bags

@[expose] public section

/-! # Effect of merging two adjacent bags -/

noncomputable section
namespace GIE.Density

open Finset GIE.Flow GIE.Packing
open scoped Classical
variable {V : Type} {G : SimpleGraph V}
variable {A B C S T W U X Y Z : Finset V} {x y z : V} {h k : ℕ}
variable [DecidableEq V]
variable {M N L : Finset (Finset V)}

def rest (M : Finset (Finset V)) (A B : Finset V) := (M.erase A).erase B

@[simp] theorem in_rest : C ∈ rest M A B ↔ C ≠ B ∧ C ≠ A ∧ C ∈ M := by
  simp [rest]

variable (m : Bags G U M) (a : A ∈ M) (b : B ∈ M)

include m a in
theorem fresh : A ∪ B ∉ rest M A B := by
  intro r
  have e := in_rest.mp r
  obtain ⟨x,k⟩ := m.nonempty _ a
  exact e.2.1 (m.unique e.2.2 a (mem_union_left _ k) k)

include m a b in
theorem Bags.merge (e : (quotient G).Adj A B) :
    Bags G U (insert (A ∪ B) (rest M A B)) := by
  have h : Bags G U (rest M A B) := m.restrict (fun _ v => (in_rest.mp v).2.2)
  have p (C) (c : C ∈ rest M A B) : Disjoint C (A ∪ B) := by
    obtain ⟨f,g,r⟩ := in_rest.mp c
    exact disjoint_union_right.mpr ⟨m.apart _ r _ a g,m.apart _ r _ b f⟩
  constructor
  · intro C c
    rcases mem_insert.mp c with rfl|u
    · exact (m.nonempty _ a).mono subset_union_left
    · exact h.nonempty _ u
  · intro C c
    rcases mem_insert.mp c with rfl|u
    · exact union_subset (m.sub _ a) (m.sub _ b)
    · exact h.sub _ u
  · intro C c
    rcases mem_insert.mp c with rfl|u
    · exact (m.solid _ a).merge (m.solid _ b) e.2
    · exact h.solid _ u
  · intro C c D d w
    rcases mem_insert.mp c with rfl|u <;> rcases mem_insert.mp d with rfl|v
    · exact (w rfl).elim
    · exact (p _ v).symm
    · exact p _ u
    · exact h.apart _ u _ v w

include m a in
theorem merged_neighbors :
    nbr (quotient G) (rest M A B) (A ∪ B) =
      nbr (quotient G) (rest M A B) A ∪ nbr (quotient G) (rest M A B) B := by
  ext C
  simp only [mem_nbr,mem_union]
  constructor
  · rintro ⟨c,_,x,t,y,d,v⟩
    rcases mem_union.mp t with r|r
    · exact .inl ⟨c,((in_rest.mp c).2.1).symm,x,r,y,d,v⟩
    · exact .inr ⟨c,(in_rest.mp c).1.symm,x,r,y,d,v⟩
  · rintro (⟨c,_,x,t,y,d,v⟩|⟨c,_,x,t,y,d,v⟩)
    · exact ⟨c,fun i => fresh m a (i.symm ▸ c),x,mem_union_left _ t,y,d,v⟩
    · exact ⟨c,fun i => fresh m a (i.symm ▸ c),x,mem_union_right _ t,y,d,v⟩

end GIE.Density
