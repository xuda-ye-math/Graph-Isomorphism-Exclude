module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! # Tight sets of a linkage are closed under unions and intersections -/

noncomputable section
namespace GIE.Flow

open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
variable {R : V → V → Prop} {X Y S T P Q : Finset V} {u v x y : V}

/-- A point may be unused. The identity option accounts for such points. -/
def near (R : V → V → Prop) (S : Finset V) : Finset V :=
  univ.filter fun y => y ∈ S ∨ ∃ x ∈ S, R x y

@[simp] theorem mem_near : y ∈ near R S ↔ y ∈ S ∨ ∃ x ∈ S, R x y := by
  simp [near]

theorem self_near : S ⊆ near R S := fun _ h => mem_near.mpr (.inl h)

theorem near_mono (h : S ⊆ T) : near R S ⊆ near R T := by
  intro y hy
  rcases mem_near.mp hy with e | ⟨x,hx,t⟩
  · exact self_near (h e)
  · exact mem_near.mpr (.inr ⟨x,h hx,t⟩)

theorem near_union (R : V → V → Prop) (S T : Finset V) :
    near R (S ∪ T) = near R S ∪ near R T := by
  ext y
  simp only [mem_near,mem_union]
  constructor
  · rintro (e | ⟨x,(e|e),h⟩)
    · exact e.imp Or.inl Or.inl
    · exact .inl (.inr ⟨x,e,h⟩)
    · exact .inr (.inr ⟨x,e,h⟩)
  · rintro ((e|⟨x,e,h⟩)|(e|⟨x,e,h⟩))
    · exact .inl (.inl e)
    · exact .inr ⟨x,.inl e,h⟩
    · exact .inl (.inr e)
    · exact .inr ⟨x,.inr e,h⟩

/-- The unmatched right vertices are the starts and the unmatched left
vertices the ends. A matching with these holes encodes disjoint paths. -/
structure Link (R : V → V → Prop) (X Y : Finset V) : Prop where
  count : X.card = Y.card
  hall : ∀ S, Disjoint S Y → S.card ≤ (near R S \ X).card

structure Tight (R : V → V → Prop) (X Y S : Finset V) : Prop where
  clear : Disjoint S Y
  exact : (near R S \ X).card = S.card

theorem tight_empty (R : V → V → Prop) (X Y : Finset V) : Tight R X Y ∅ :=
  ⟨disjoint_empty_left _,by simp [near]⟩

theorem Link.together (h : Link R X Y) (a : Tight R X Y S) (b : Tight R X Y T) :
    Tight R X Y (S ∪ T) ∧ Tight R X Y (S ∩ T) ∧
    (near R S \ X) ∩ (near R T \ X) = near R (S ∩ T) \ X := by
  have r : Disjoint (S ∪ T) Y := Finset.disjoint_union_left.mpr ⟨a.clear,b.clear⟩
  have l : Disjoint (S ∩ T) Y := Disjoint.mono_left inter_subset_left a.clear
  have e : near R (S ∩ T) \ X ⊆ (near R S \ X) ∩ (near R T \ X) := by
    intro i hi
    obtain ⟨m,u⟩ := mem_sdiff.mp hi
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨near_mono inter_subset_left m,u⟩,
      mem_sdiff.mpr ⟨near_mono inter_subset_right m,u⟩⟩
  have f := card_union_add_card_inter (near R S \ X) (near R T \ X)
  rw [← union_sdiff_distrib,← near_union,a.exact,b.exact] at f
  have g := card_union_add_card_inter S T
  have i := h.hall _ r
  have j := h.hall _ l
  have k := card_le_card e
  exact ⟨⟨r,by omega⟩,⟨l,by omega⟩,(eq_of_subset_of_card_le e (by omega)).symm⟩

end GIE.Flow
