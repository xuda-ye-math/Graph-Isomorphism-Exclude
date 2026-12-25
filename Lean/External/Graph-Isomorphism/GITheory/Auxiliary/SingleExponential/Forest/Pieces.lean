module

public import GITheory.Auxiliary.SingleExponential.Forest.Normalize

@[expose] public section

/-!
# Completing the independent domains by fixed singletons

Take each distinct aligned domain once. All remaining letters are fixed
and may be added as singleton domains. A nontrivial normalized group has
a nonempty domain of size at most a twelfth of the original degree, so
this size bound holds for the singletons as well.
-/

noncomputable section
namespace GI.Auxiliary.SingleExponential.Forest

open Equiv

variable {X : Type} [Fintype X] [DecidableEq X] {H : Subgroup (Perm X)}

structure Pieces (H : Subgroup (Perm X)) where
  sets : Finset (Finset X)
  separate : Separate sets
  full : sets.biUnion id = Finset.univ
  independent : ∀ d ∈ sets, Independent H d
  small : ∀ d ∈ sets, 12 * d.card ≤ Fintype.card X

namespace Tree.Crown

variable {T : Tree X} (R : T.Crown H)

def areas : Finset (Finset X) := Finset.univ.image R.area

def unused := (R.areas.biUnion id)ᶜ

def pieces := R.areas ∪ R.unused.image (fun x => {x})

theorem area_nonempty (u : T.tops H) : (R.area u).Nonempty :=
  (T.inhabited _ (T.top_node u.property)).mono (R.self_le u)

theorem separate_areas : Separate R.areas := by
  constructor
  · intro d hd
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hd
    exact R.area_nonempty u
  intro d hd e he h
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp he
  exact R.disjoint_area u v (fun h' => h (R.equal_area u v h'))

theorem unused_outside {x : X} (hx : x ∈ R.unused) {d : Finset X} (hd : d ∈ R.areas) :
    x ∉ d := fun h => Finset.mem_compl.mp hx (Finset.mem_biUnion.mpr ⟨d,hd,h⟩)

theorem unused_fixed {x : X} (hx : x ∈ R.unused) : ∀ g ∈ H, g x = x := by
  intro g hg
  by_contra hn
  obtain ⟨u,hu,hxu⟩ := T.top_covers R.valid hg hn
  let v : T.tops H := ⟨u,hu⟩
  exact R.unused_outside hx (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩) (R.self_le v hxu)

theorem separate_pieces : Separate R.pieces := by
  constructor
  · intro d hd
    rcases Finset.mem_union.mp hd with h|h
    · exact R.separate_areas.nonempty _ h
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.singleton_nonempty _
  intro d hd e he hn
  rcases Finset.mem_union.mp hd with hd|hd <;> rcases Finset.mem_union.mp he with he|he
  · exact R.separate_areas.disjoint hd he hn
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    exact Finset.disjoint_singleton_right.mpr (R.unused_outside hx hd)
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
    exact Finset.disjoint_singleton_left.mpr (R.unused_outside hx he)
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp he
  exact Finset.disjoint_singleton.mpr (fun h => hn (h ▸ rfl))

theorem full_pieces : R.pieces.biUnion id = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro x
  by_cases hx : x ∈ R.unused
  · exact Finset.mem_biUnion.mpr ⟨{x},Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨x,hx,rfl⟩),Finset.mem_singleton_self _⟩
  have hm : x ∈ R.areas.biUnion id := by simpa only [unused,Finset.mem_compl,not_not] using hx
  obtain ⟨d,hd,hx⟩ := Finset.mem_biUnion.mp hm
  exact Finset.mem_biUnion.mpr ⟨d,Finset.mem_union_left _ hd,hx⟩

theorem independent_pieces (h : ∀ u, Independent H (R.area u)) :
    ∀ d ∈ R.pieces, Independent H d := by
  intro d hd
  rcases Finset.mem_union.mp hd with hd|hd
  · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hd
    exact h u
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
  apply Independent.pointwise
  intro g hg y hy
  rw [Finset.mem_singleton.mp hy]
  exact R.unused_fixed hx g hg

theorem degree_floor (hn : H ≠ ⊥)
    (h : ∀ u, 12 * (R.area u).card ≤ Fintype.card X) : 12 ≤ Fintype.card X := by
  have h' : Nontrivial H := H.nontrivial_iff_ne_bot.mpr hn
  obtain ⟨g,hg,hg'⟩ := H.exists_ne_one_of_nontrivial
  obtain ⟨x,hx⟩ := not_forall.mp (mt (fun he => Perm.ext he) hg')
  obtain ⟨u,hu,_⟩ := T.top_covers R.valid hg hx
  let v : T.tops H := ⟨u,hu⟩
  exact (Nat.le_mul_of_pos_right _ (Finset.card_pos.mpr (R.area_nonempty v))).trans (h v)

def packet (hn : H ≠ ⊥) (hs : ∀ u, 12 * (R.area u).card ≤ Fintype.card X)
    (hi : ∀ u, Independent H (R.area u)) : Pieces H where
  sets := R.pieces
  separate := R.separate_pieces
  full := R.full_pieces
  independent := R.independent_pieces hi
  small := by
    intro d hd
    rcases Finset.mem_union.mp hd with hd|hd
    · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hd
      exact hs u
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hd
    rw [Finset.card_singleton,mul_one]
    exact R.degree_floor hn hs

end Tree.Crown

theorem Tree.Normalized.parts {T : Tree X} (h : T.Normalized H) (hn : H ≠ ⊥) :
    Series H ∧ 12 ≤ Fintype.card X ∧ Nonempty (Pieces H) := by
  obtain ⟨R,hr⟩ := h
  have hs := fun u => (hr u).2.1
  exact ⟨R.reduced.series R.valid,R.degree_floor hn hs,⟨R.packet hn hs (fun u => (hr u).2.2)⟩⟩

end GI.Auxiliary.SingleExponential.Forest
