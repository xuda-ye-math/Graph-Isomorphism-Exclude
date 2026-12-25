module

public import GIReduce.Vector.Selection.Areas

@[expose] public section

/-!
# A deterministic catalog for all later active subsets

The primitive trees are built on the original orbits, once only.
The sum of arities is at most three times the original degree.
The root is used when every orbit contributes at most b points.
-/

namespace GI.Selection

open GI.Tables GI.Tables.Subset

variable {G X : Type} [Group G] [DecidableEq X] [Fintype X] (ρ : RightAction G X)
    (gs : List G) (hg : listGroup gs = ⊤) (dom : Domain X)
    {d : ℕ} (hd : 5 ≤ d) (hs : Sizes d G)

def branch (i : Id ρ gs hg dom) :
    Fragment ρ d (Fintype.card X) _ _ (leaves ρ gs hg dom i) :=
  flatten hd hs (leaves ρ gs hg dom i)
    (Hierarchy.build gs hg _ (row_pos ρ gs hg dom i) (Roster.transitive ρ gs hg _))
    (Roster.orbit_size ρ gs hg _)

def bundle (i : Id ρ gs hg dom) := (branch ρ gs hg dom hd hs i).sites

def forest := (List.finRange _).flatMap (bundle ρ gs hg dom hd hs)

theorem forest_closed : Closed (forest ρ gs hg dom hd hs) := by
  intro v hv g
  obtain ⟨i,hi,hv⟩ := List.mem_flatMap.mp hv
  obtain ⟨w,hw,he⟩ := (branch ρ gs hg dom hd hs i).closed v hv g
  exact ⟨w,List.mem_flatMap.mpr ⟨i,hi,hw⟩,he⟩

theorem forest_price : ∀ v ∈ forest ρ gs hg dom hd hs, Priced d (Fintype.card X) v := by
  intro v hv
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hv
  exact (branch ρ gs hg dom hd hs i).price v hi

theorem forest_weight : weight (forest ρ gs hg dom hd hs) ≤ 2*Fintype.card X := by
  have h (l : List (Id ρ gs hg dom)) :
      weight (l.flatMap (bundle ρ gs hg dom hd hs)) ≤
        2*(l.map fun i => (row ρ gs hg dom i).points.length).sum := by
    induction l with
    | nil => exact Nat.zero_le _
    | cons i l ih =>
      rw [List.flatMap_cons,weight_append,List.map_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add (branch ρ gs hg dom hd hs i).weight_le ih
  have he := h (List.finRange _)
  rw [← List.ofFn_eq_map,List.sum_ofFn,sum_lengths] at he
  exact he

theorem ready (E : Finset X) (b : ℕ) (hb : 0 < b) (he : b ≤ E.card) :
    ∃ v ∈ root ρ gs hg dom :: forest ρ gs hg dom hd hs, v.Ready E b := by
  by_cases h : ∀ i, (E ∩ area ρ gs hg dom i).card ≤ b
  · refine ⟨_,List.mem_cons_self,?_,h⟩
    apply he.trans
    apply Finset.card_le_card
    intro x hx
    obtain ⟨i,hi⟩ := all_areas ρ gs hg dom x
    exact (Site.mem_portion _ _ _ _).mpr ⟨hx,i,Finset.mem_univ _,hi⟩
  · obtain ⟨i,hi⟩ := not_forall.mp h
    have hsmall (j) : (E ∩ (leaves ρ gs hg dom i).cell j).card ≤ b := by
      apply (Finset.card_le_card Finset.inter_subset_right).trans
      exact (Finset.card_singleton _).le.trans hb
    obtain ⟨v,hv,hv'⟩ := (branch ρ gs hg dom hd hs i).ready E b hsmall
      (by rw [leaves_total]; exact lt_of_not_ge hi)
    exact ⟨v,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,hv⟩),hv'⟩

def buildNonempty [Nonempty X] : Family ρ d (Fintype.card X) where
  sites := root ρ gs hg dom :: forest ρ gs hg dom hd hs
  closed := (root_closed ρ gs hg dom).append (forest_closed ρ gs hg dom hd hs)
  price v hv := by
    rcases List.mem_cons.mp hv with rfl|he
    · exact root_price _ _ _ _ _
    · exact forest_price _ _ _ _ hd hs _ he
  weight_le := by
    rw [weight,List.map_cons,List.sum_cons]
    exact (Nat.add_le_add (centers_length ρ gs hg dom) (forest_weight ρ gs hg dom hd hs)).trans_eq
      (by omega)
  ready := ready ρ gs hg dom hd hs

def build : Family ρ d (Fintype.card X) :=
  if hz : 0 < Fintype.card X then
    let := Fintype.card_pos_iff.mp hz
    buildNonempty ρ gs hg dom hd hs
  else
    { sites := []
      closed := by intro v h; contradiction
      price := by intro v h; contradiction
      weight_le := Nat.zero_le _
      ready := by intro E b hb he; exact False.elim (hz (hb.trans_le (he.trans E.card_le_univ))) }

end GI.Selection
