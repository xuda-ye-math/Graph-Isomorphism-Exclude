module

public import GIE.Flow.Tight

@[expose] public section

/-! # A single obstruction to extending any pair of prescribed endpoint sets -/

noncomputable section
namespace GIE.Flow

open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
variable {R : V → V → Prop} {X Y S T P Q : Finset V} {u v x y : V}

theorem Link.top (h : Link R X Y) :
    Tight R X Y Yᶜ ∧ near R Yᶜ \ X = Xᶜ := by
  have d : Disjoint Yᶜ Y := disjoint_compl_left
  have a : near R Yᶜ \ X ⊆ Xᶜ :=
    fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2
  have e : near R Yᶜ \ X = Xᶜ := eq_of_subset_of_card_le a (by
    rw [card_compl,h.count,← card_compl]
    exact h.hall _ d)
  exact ⟨⟨d,by rw [e,card_compl,card_compl,h.count]⟩,e⟩

theorem Link.blocked (h : Link R X Y) (hx : x ∉ X) (hy : y ∉ Y)
    (b : ¬Link R (insert x X) (insert y Y)) :
    ∃ S, Tight R X Y S ∧ x ∈ near R S \ X ∧ y ∉ S := by
  by_contra k
  apply b
  refine ⟨by rw [card_insert_of_notMem hx,card_insert_of_notMem hy,h.count],?_⟩
  intro S hs
  obtain ⟨v,d⟩ := Finset.disjoint_insert_right.mp hs
  have l : near R S \ insert x X = (near R S \ X).erase x := by
    ext; simp [and_assoc,and_comm]
  rw [l]
  have m := h.hall S d
  by_cases e : x ∈ near R S \ X
  · have a : (near R S \ X).card ≠ S.card := fun a => k ⟨S,⟨d,a⟩,e,v⟩
    rw [card_erase_of_mem e]
    omega
  · rwa [erase_eq_of_notMem e]

theorem Link.avoid (h : Link R X Y) (hx : x ∉ X) (Q : Finset V)
    (b : ∀ y ∈ Q, y ∉ Y → ¬ Link R (insert x X) (insert y Y)) :
    ∃ S, Tight R X Y S ∧ x ∈ near R S \ X ∧ Disjoint S Q := by
  induction Q using Finset.induction_on with
  | empty => exact ⟨_,h.top.1,by rw [h.top.2]; exact mem_compl.mpr hx,disjoint_empty_right _⟩
  | @insert y Q _ ih =>
    obtain ⟨S,a,c,d⟩ := ih (fun i hi => b i (mem_insert_of_mem hi))
    by_cases hy : y ∈ Y
    · exact ⟨S,a,c,Finset.disjoint_insert_right.mpr ⟨fun m => disjoint_left.mp a.clear m hy,d⟩⟩
    obtain ⟨T,e,f,g⟩ := h.blocked hx hy (b _ (mem_insert_self _ _) hy)
    obtain ⟨_,p,t⟩ := h.together a e
    exact ⟨_,p,t ▸ mem_inter.mpr ⟨c,f⟩,Finset.disjoint_insert_right.mpr
      ⟨fun m => g (mem_inter.mp m).2,d.mono_left inter_subset_left⟩⟩

theorem Link.separate (h : Link R X Y) (P Q : Finset V)
    (b : ∀ x ∈ P, x ∉ X → ∀ y ∈ Q, y ∉ Y → ¬ Link R (insert x X) (insert y Y)) :
    ∃ S, Tight R X Y S ∧ P \ X ⊆ near R S ∧ Disjoint S Q := by
  induction P using Finset.induction_on with
  | empty => exact ⟨_,tight_empty _ _ _,by simp,disjoint_empty_left _⟩
  | @insert x P _ ih =>
    obtain ⟨S,a,c,d⟩ := ih (fun i hi => b i (mem_insert_of_mem hi))
    by_cases hx : x ∈ X
    · refine ⟨S,a,fun i hi => c ?_,d⟩
      obtain ⟨u,v⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨(mem_insert.mp u).resolve_left (fun e => v (e.symm ▸ hx)),v⟩
    obtain ⟨T,e,f,g⟩ := h.avoid hx Q (b _ (mem_insert_self _ _) hx)
    refine ⟨_,(h.together a e).1,?_,Finset.disjoint_union_left.mpr ⟨d,g⟩⟩
    intro i hi
    rw [near_union]
    obtain ⟨u,v⟩ := mem_sdiff.mp hi
    rcases mem_insert.mp u with rfl|w
    · exact mem_union_right _ (mem_sdiff.mp f).1
    · exact mem_union_left _ (c (mem_sdiff.mpr ⟨w,v⟩))

structure Barrier (R : V → V → Prop) (P Q : Finset V) (k : ℕ) (S Z : Finset V) : Prop where
  size : Z.card ≤ k
  entry : P ⊆ S ∪ Z
  step : ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, R x y → y ∈ S ∪ Z
  exit : Disjoint S Q

theorem Link.barrier (h : Link R X Y) (P Q : Finset V)
    (b : ∀ x ∈ P, x ∉ X → ∀ y ∈ Q, y ∉ Y → ¬ Link R (insert x X) (insert y Y)) :
    ∃ S Z, Barrier R P Q X.card S Z := by
  obtain ⟨S,a,c,d⟩ := h.separate P Q b
  let B := (near R S \ X) ∪ X
  have t : near R S ⊆ B := by simp [B]
  have e : S ⊆ B := self_near.trans t
  have eq : S ∪ (B \ S) = B := by rw [union_sdiff_self_eq_union,union_eq_right.mpr e]
  refine ⟨S,B \ S,?_,?_,?_,d⟩
  · rw [card_sdiff_of_subset e]
    have u : B.card ≤ S.card + X.card :=
      (card_union_le _ _).trans_eq (congrArg (· + X.card) a.exact)
    omega
  · rw [eq]
    intro x hx
    by_cases l : x ∈ X
    · exact mem_union_right _ l
    · exact t (c (mem_sdiff.mpr ⟨hx,l⟩))
  · rw [eq]
    exact fun x hx y f => t (mem_near.mpr (.inr ⟨x,hx,f⟩))

theorem empty (R : V → V → Prop) : Link R ∅ ∅ :=
  ⟨rfl,fun S _ => by rw [sdiff_empty]; exact card_le_card self_near⟩

end GIE.Flow
