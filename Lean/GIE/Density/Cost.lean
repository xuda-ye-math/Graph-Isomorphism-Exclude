module

public import GIE.Density.Merge

@[expose] public section

/-! # Exactly one edge plus the common neighbors are lost -/

noncomputable section
namespace GIE.Density

open Finset GIE.Flow GIE.Packing
open scoped Classical
variable {V : Type} {G : SimpleGraph V}
variable {A B C S T W U X Y Z : Finset V} {x y z : V} {h k : ℕ}
variable [DecidableEq V]
variable {M N L : Finset (Finset V)}

theorem common : nbr G (nbr G S x) y = nbr G S x ∩ nbr G S y := by
  ext z
  simp only [mem_nbr,mem_inter]
  exact ⟨fun h => ⟨h.1,h.1.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem common_rest :
    nbr (quotient G) (rest M A B) A ∩ nbr (quotient G) (rest M A B) B =
      nbr (quotient G) (nbr (quotient G) M A) B := by
  ext C
  simp only [mem_nbr,mem_inter,in_rest]
  exact ⟨fun h => ⟨⟨h.1.1.2.2,h.1.2⟩,h.2.2⟩,fun ⟨⟨c,d⟩,e⟩ =>
    ⟨⟨⟨e.ne.symm,d.ne.symm,c⟩,d⟩,⟨e.ne.symm,d.ne.symm,c⟩,e⟩⟩

theorem next_to (a : B ∈ M) (e : (quotient G).Adj A B) :
    nbr (quotient G) M A = insert B (nbr (quotient G) (rest M A B) A) := by
  ext C
  simp only [mem_nbr,in_rest,mem_insert]
  constructor
  · rintro ⟨c,u⟩
    exact or_iff_not_imp_left.mpr fun v => ⟨⟨v,u.ne.symm,c⟩,u⟩
  · rintro (rfl|⟨c,u⟩)
    · exact ⟨a,e⟩
    · exact ⟨c.2.2,u⟩

theorem merge_cost (m : Bags G U M) (a : A ∈ M) (b : B ∈ M) (e : (quotient G).Adj A B) :
    ∃ L, Bags G U L ∧ L.card+1 = M.card ∧
      size (quotient G) M = size (quotient G) L + 2 +
        2*deg (quotient G) (nbr (quotient G) M A) B := by
  let P := rest M A B
  have c : B ∈ M.erase A := mem_erase.mpr ⟨e.ne.symm,b⟩
  refine ⟨insert (A ∪ B) P,m.merge a b e,?_,?_⟩
  · rw [card_insert_of_notMem (fresh m a)]
    exact (congrArg (· + 1) (card_erase_add_one c)).trans (card_erase_add_one a)
  · have r : deg (quotient G) M A = deg (quotient G) P A + 1 := by
      unfold deg
      rw [next_to b e,card_insert_of_notMem (by simp)]
    have s : deg (quotient G) (M.erase A) B = deg (quotient G) P B := by
      have l : nbr (quotient G) (M.erase A) B = nbr (quotient G) P B := by
        ext C
        simp only [mem_nbr,mem_erase,P,in_rest]
        exact ⟨fun v => ⟨⟨v.2.ne.symm,v.1⟩,v.2⟩,fun v => ⟨v.1.2,v.2⟩⟩
      exact congrArg card l
    have u : deg (quotient G) P (A ∪ B) + deg (quotient G) (nbr (quotient G) M A) B =
        deg (quotient G) P A + deg (quotient G) P B := by
      unfold deg P
      rw [merged_neighbors m a,← common_rest,card_union_add_card_inter]
    rw [erase_size _ a,erase_size _ c,r,s,insert_size _ (fresh m a)]
    simp only [P,rest] at u ⊢
    omega

end GIE.Density
