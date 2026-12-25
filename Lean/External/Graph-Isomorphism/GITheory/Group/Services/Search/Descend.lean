module

public import GITheory.Group.Services.Search.Elevate
public import GITheory.Group.Services.Search.Containment

@[expose] public section

/-!
# Finding the last nontrivial derived subgroup

When the normal closure of a recursive answer is solvable, each
nonterminal step reduces its order by at least a factor of two.
Generators are kept in the original permutation domain throughout.
-/

namespace GI.Service

open Subgroup

variable {G X : Type*} [Group G]

theorem strict_derived (H : Subgroup G) [Group.IsSolvable H] (hn : H ≠ ⊥) :
    ⁅H,H⁆ < H := by
  have : Nontrivial H := H.nontrivial_iff_ne_bot.mpr hn
  refine lt_of_le_of_ne (commutator_le_self _) ?_
  intro he
  apply (Group.IsSolvable.commutator_lt_top_of_nontrivial H).ne
  apply map_injective H.subtype_injective
  rw [commutator_def,map_commutator,Subgroup.map_top,subtype_range,he]

def trivial [DecidableEq G] (l : List G) := l.all fun g => decide (g = 1)

theorem trivial_iff [DecidableEq G] (l : List G) : trivial l ↔ listGroup l = ⊥ := by
  simp [trivial,listGroup,closure_eq_bot_iff,Set.subset_def]

namespace Domain

variable [Fintype X] [DecidableEq X] [DecidableEq G] (D : Domain G X)
    (s : List G) (hs : listGroup s = ⊤)

def descend : (k : ℕ) → (l : List G) → (listGroup l).Normal → Group.IsSolvable (listGroup l) →
    listGroup l ≠ ⊥ → Nat.card (listGroup l) ≤ 2 ^ k → Piece G (Fintype.card X)
  | 0, l, _, _, hn, hc => by
    have : Finite G := Finite.of_injective _ D.faithful
    exact False.elim (((listGroup l).one_lt_card_iff_ne_bot.mpr hn).not_ge hc)
  | k+1, l, hN, hsol, hn, hc => by
    let t := NormalList.bracket D.ρ D.points s l l
    have he : listGroup t = ⁅listGroup l,listGroup l⁆ :=
      NormalList.bracket_correct _ _ _ D.faithful D.covers hs l l
    if hb : trivial t then
      have ha : IsMulCommutative (listGroup l) :=
        le_centralizer_iff_isMulCommutative.mp
          (commutator_eq_bot_iff_le_centralizer.mp (he.symm.trans ((trivial_iff t).mp hb)))
      exact ⟨listGroup l,hN,hn,.inl ha,D.reduce l,D.reduce_eq l,D.reduce_bound l⟩
    else
      have : Finite G := Finite.of_injective _ D.faithful
      have hlt : listGroup t < listGroup l := he.symm ▸ strict_derived _ hn
      have hs' := Group.isSolvable_of_isSolvable_injective (inclusion_injective hlt.le)
      rw [pow_succ'] at hc
      exact descend k t (by rw [he]; infer_instance) hs' (mt (trivial_iff t).mpr hb)
        (Nat.le_of_mul_le_mul_left ((subgroup_doubles hlt).trans hc) (by decide))

def elevate {S : Subgroup G} [S.Normal] {m : ℕ} (A : Piece S m) :
    Piece G (Fintype.card X) := by
  have : Finite G := Finite.of_injective _ D.faithful
  have he := D.grow_eq hs A
  if ha : A.abelian then
    have := A.abelian_iff.mp ha
    have hsol := solvable_hull (A := A.sub)
    apply D.descend s hs (Fintype.card X ^ 2) (D.grow s A)
    · rw [he]; infer_instance
    · rwa [he]
    · rw [he]; exact hull_nontrivial A.ne
    · rw [he,pow_two,← Nat.card_eq_fintype_card]
      exact (hull A.sub).card_le_card_group.trans (card_le_degree_pow _ D.faithful)
  else
    have hn := mt A.abelian_iff.mpr ha
    exact D.minimal _ he (minimal_hull (A.kind.resolve_left hn) hn)

end Domain
end GI.Service
