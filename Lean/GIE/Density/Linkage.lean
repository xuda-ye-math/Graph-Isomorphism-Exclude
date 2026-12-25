module

public import GIE.Density.Cohesion

@[expose] public section

/-! # Hall's inequalities after deletion of fewer than the connectivity threshold -/

noncomputable section
namespace GIE.Density

open Finset GIE.Flow GIE.Packing
open scoped Classical
variable {V : Type} {G : SimpleGraph V}
variable {A B C S T W U X Y Z : Finset V} {x y z : V} {h k m n d : ℕ}
variable [DecidableEq V]

def arcs (G : SimpleGraph V) (A : Finset V) (x y : V) :=
  x ∈ A ∧ y ∈ A ∧ G.Adj x y

variable [Fintype V]

theorem Cohesive.link (h : Cohesive G A k) (a : X ⊆ A) (b : Y ⊆ A)
    (w : X.card = Y.card) (c : X.card ≤ k) : Link (arcs G A) X Y := by
  refine ⟨w,?_⟩
  intro S d
  let N := near (arcs G A) S
  have n : S ⊆ N := self_near
  by_cases u : (S ∩ A).Nonempty
  · have q : S.card + X.card ≤ N.card := by
      by_cases v : (A \ N).Nonempty
      · have e : Separate G (S ∩ A) (A \ N) := by
          constructor
          · exact disjoint_left.mpr fun i r t => (mem_sdiff.mp t).2 (n (mem_inter.mp r).1)
          · intro i r j t h
            exact (mem_sdiff.mp t).2 (mem_near.mpr (.inr ⟨i,(mem_inter.mp r).1,
              (mem_inter.mp r).2,(mem_sdiff.mp t).1,h⟩))
        have z := h _ inter_subset_right u _ sdiff_subset v e
        have g := card_inter_add_card_sdiff S A
        have f := card_inter_add_card_sdiff A N
        have l := card_inter_add_card_sdiff N A
        rw [inter_comm A N] at f
        have m := card_le_card (sdiff_subset_sdiff n (Subset.refl A))
        omega
      · have l := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp v)
        rw [w,← card_union_of_disjoint d]
        exact card_le_card (union_subset n (b.trans l))
    have f := card_inter_add_card_sdiff N X
    have l : (N ∩ X).card ≤ X.card := card_le_card inter_subset_right
    change S.card ≤ (N \ X).card
    omega
  · apply card_le_card
    exact fun x hx => mem_sdiff.mpr ⟨n hx,fun i => u ⟨x,mem_inter.mpr ⟨hx,a i⟩⟩⟩

end GIE.Density
