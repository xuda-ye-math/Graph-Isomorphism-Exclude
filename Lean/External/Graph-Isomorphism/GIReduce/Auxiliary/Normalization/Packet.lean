module

public import GIReduce.Position.Batches.Transversal
public import GITheory.Table.BoundedSchreier

@[expose] public section

/-!
# A single bounded coset search gives both kinds of generators

The old generators produce representatives of the right cosets of
the subgroup. Schreier generators from the same search present the
subgroup for every child, once per branching node.
-/

namespace GI.Auxiliary.Normalization

open GI.Position.Batches GI.Tables.Bounded GI.Sift

variable {G : Type*} [Group G]

structure Packet (L : Subgroup G) (m : ℕ) where
  tails : List G
  gens : List G
  covers : Covers L tails
  top : listGroup gens = L
  count : tails.length ≤ L.index
  size : gens.length = tails.length * (2*m)

namespace Packet

variable (L : Subgroup G) (p : G → Bool) (h : ∀ g, p g = true ↔ g ∈ L)
    (l : List G) (hl : listGroup l = ⊤) (n : ℕ) (hn : L.index ≤ n)

theorem coset_stabilizer :
    (cosets L).stabilizer (QuotientGroup.mk 1) = L := by
  ext x
  simpa using cosets_iff L x 1

variable [Finite G]

omit [Finite G] in
theorem distinct [DecidableEq (G ⧸ L)] (m : ℕ) [Finite (G ⧸ L)] :
    (stages (cosets L) (QuotientGroup.mk 1) l m).length ≤ L.index := by
  let := Fintype.ofFinite (G ⧸ L)
  rw [← reached_card,Subgroup.index_eq_card,Nat.card_eq_fintype_card]
  exact Finset.card_le_univ _

include hl hn h in
def build : Packet L l.length := by
  let := cosetEq L p h
  let r := cosets L
  let a : G ⧸ L := QuotientGroup.mk 1
  let rs := (representatives r a l n).getD []
  have he : representatives r a l n = some rs := by
    obtain ⟨R,hR⟩ := representatives_complete (ρ := r) (x := a) (s := l)
      (cap := n) (fun m => (distinct L l m).trans hn)
    simp [rs,hR]
  have ht := (representatives_valid he).2
  refine ⟨rs,schreierList r a l rs,?_,?_,?_,schreierList_length _ _ _ _⟩
  · intro g
    obtain ⟨t,ht',e⟩ := ht.complete g (hl.symm ▸ Subgroup.mem_top _)
    exact ⟨t,ht',(cosets_iff L g t).mp e.symm⟩
  · rw [schreier_correct ht,hl,top_inf_eq]
    exact coset_stabilizer L
  · have hn' : 0 < n := by
      have hpos : 0 < L.index := by
        rw [Subgroup.index_eq_card]
        exact Nat.card_pos
      exact hpos.trans_le hn
    obtain ⟨_,m,hm,_⟩ := search_success (n := 0) he (by exact hn')
    rw [hm]
    exact distinct L l m

end Packet

end GI.Auxiliary.Normalization
