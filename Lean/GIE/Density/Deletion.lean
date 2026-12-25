module

public import GIE.Density.Edges

@[expose] public section

/-! # Local edge counts after a vertex deletion or a separation -/

noncomputable section
namespace GIE.Density

open Finset GIE.Flow GIE.Packing
open scoped Classical
variable {V : Type} {G : SimpleGraph V}
variable {A B C S T W U X Y Z : Finset V} {x y z : V} {h k m n d : ℕ}
variable [DecidableEq V]

theorem insert_size (G : SimpleGraph V) (a : x ∉ A) :
    size G (insert x A) = size G A + 2 * deg G A x := by
  rw [← singleton_union,sizes G (disjoint_singleton_left.mpr a)]
  have u : size G {x} = 0 := by
    have t := size_lt G (singleton_nonempty x)
    rw [card_singleton] at t
    omega
  rw [u,zero_add,mass,sum_singleton]
  rfl

theorem erase_size (G : SimpleGraph V) (a : x ∈ A) :
    size G A = size G (A.erase x) + 2 * deg G A x := by
  have e := insert_size G (notMem_erase x A)
  rw [insert_erase a] at e
  have t : nbr G (A.erase x) x = nbr G A x := by
    ext y
    rw [mem_nbr,mem_nbr,mem_erase]
    exact ⟨fun v => ⟨v.1.2,v.2⟩,fun v => ⟨⟨v.2.ne.symm,v.1⟩,v.2⟩⟩
  unfold deg at *
  rwa [t] at e

theorem remaining (G : SimpleGraph V) :
    deg G A x ≤ deg G (A \ S) x + S.card := by
  apply le_trans _ (card_union_le (nbr G (A \ S) x) S)
  apply card_le_card
  intro y e
  obtain ⟨a,b⟩ := mem_nbr.mp e
  by_cases h : y ∈ S
  · exact mem_union_right _ h
  · exact mem_union_left _ (mem_nbr.mpr ⟨mem_sdiff.mpr ⟨a,h⟩,b⟩)

def Separate (G : SimpleGraph V) (S T : Finset V) :=
  Disjoint S T ∧ ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y

omit [DecidableEq V] in
theorem Separate.swap (h : Separate G S T) : Separate G T S :=
  ⟨h.1.symm,fun _ a _ b e => h.2 _ b _ a e.symm⟩

theorem Separate.cover (h : Separate G S T) (u : S ⊆ A) :
    size G A ≤ size G (A \ S) + size G (A \ T) := by
  have d := sdiff_disjoint (s := S) (t := A)
  have sub : S ⊆ A \ T := fun _ w => mem_sdiff.mpr ⟨u w,disjoint_left.mp h.1 w⟩
  have b : mass G.Adj S (A \ S) ≤ mass G.Adj S ((A \ T) \ S) := by
    apply mass_into Subset.rfl
    intro x hx y hy e
    obtain ⟨a,s⟩ := mem_sdiff.mp hy
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨a,fun t => h.2 _ hx _ t e⟩,s⟩
  have e := sizes G d.symm
  have r := sizes G (sdiff_disjoint (s := S) (t := A \ T)).symm
  rw [union_sdiff_of_subset u] at e
  rw [union_sdiff_of_subset sub] at r
  omega

theorem Separate.room (h : Separate G S T) (u : S ⊆ A) (v : x ∈ S) :
    deg G A x < (A \ T).card := by
  apply card_lt_card
  have b : nbr G A x ⊆ A \ T := fun y e => mem_sdiff.mpr
    ⟨(mem_nbr.mp e).1,fun w => h.2 _ v y w (mem_nbr.mp e).2⟩
  exact (ssubset_iff_of_subset b).mpr
    ⟨x,mem_sdiff.mpr ⟨u v,disjoint_left.mp h.1 v⟩,fun e => (mem_nbr.mp e).2.ne rfl⟩

end GIE.Density
