module

public import GIE.Routes.Select

@[expose] public section

/-! # Keeping the whole terminal bag of a clean arm -/

noncomputable section
namespace GIE.Routes

open Finset GIE.Flow GIE.Packing GIE.Density
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B D U : Finset V} {x y z : V}
variable {M : Finset (Finset V)}
variable {I : Type} {a : I ↪ V} {f : I → Line G} {i j r : I} {p q : Line G}
variable [Fintype I]

variable [DecidableEq V]

def tube (p : Line G) : Finset V := p.walk.support.toFinset ∪ p.dest

@[simp] theorem in_tube : x ∈ tube p ↔ x ∈ p.walk.support ∨ x ∈ p.dest := by
  simp [tube]

omit [Fintype I] in
theorem Family.sub (s : Family U M a f) (w : Bags G U M) (i : I) : tube (f i) ⊆ U := by
  intro x u
  exact (in_tube.mp u).elim ((s.path i).sub x) (fun h => w.sub _ (s.path i).bag h)

omit [Fintype I] in
theorem Family.apart (s : Family U M a f) (w : Bags G U M)
    (u : clean f i) (v : clean f j) (t : i ≠ j) :
    Disjoint (tube (f i)) (tube (f j)) := by
  refine disjoint_left.mpr ?_
  intro x l r
  rcases in_tube.mp l with h|h <;> rcases in_tube.mp r with b|b
  · exact (s.sep t).2 x h b
  · exact t (v _ ⟨_,h,b⟩)
  · exact t.symm (u _ ⟨_,b,h⟩)
  · exact t (s.unique (w.unique (s.path i).bag (s.path j).bag h b))

theorem Optimal.empty (s : Optimal U M a f) (w : Bags G U M)
    (d : D ∈ M) (u : unused f D) (i : I) : Disjoint (tube (f i)) D := by
  refine disjoint_left.mpr ?_
  intro x l r
  rcases in_tube.mp l with h|h
  · exact s.avoid w d u i ⟨_,h,r⟩
  · exact u i (w.unique (s.path i).bag d h r)

omit [Fintype I] in
theorem Family.to_dest (s : Family U M a f) (w : Bags G U M)
    (b : x ∈ (f i).dest) : Inside G (tube (f i)) (a i) x := by
  have h := s.path i
  rw [← h.source]
  exact Inside.connect ⟨(f i).walk,fun _ u => List.mem_toFinset.mpr u⟩
    (w.solid _ h.bag _ h.endAt _ b)

omit [Fintype I] in
theorem Family.to_middle (s : Family U M a f) (w : Bags G U M)
    (e : (quotient G).Adj (f i).dest D) (d : D ∈ M) (b : x ∈ D) :
    Inside G (tube (f i) ∪ D) (a i) x := by
  obtain ⟨_,y,h,z,l,v⟩ := e
  exact ((s.to_dest w h).mono subset_union_left).trans
    ((Inside.edge v (mem_union_left _ (in_tube.mpr (.inr h))) (mem_union_right _ l)).trans
      ((w.solid _ d _ l _ b).mono subset_union_right))

end GIE.Routes
