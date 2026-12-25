module

public import GITheory.Group.Services.Search.Quotient
public import GITheory.Group.Services.Search.Dichotomy

@[expose] public section

/-!
# Compact normal subgroups of a faithful permutation cover

No bounded-factor hypothesis is imposed on this cover. All tests
use sifting in the original domain, even when the object being
studied is a quotient by a large invisible denominator.
-/

namespace GI.Vector.Affine.Search

open GI.Service Subgroup

variable {G X : Type} [Group G] {n : ℕ}

structure Node (G : Type) [Group G] (n : ℕ) where
  group : Subgroup G
  normal : group.Normal
  gens : List G
  generated : listGroup gens = group
  short : gens.length ≤ n^2

attribute [instance] Node.normal

namespace Node

def bot (G : Type) [Group G] (n : ℕ) : Node G n :=
  ⟨⊥,inferInstance,[],by simp [listGroup],Nat.zero_le _⟩

variable [Fintype X] [DecidableEq X] [DecidableEq G] (D : Domain G X)
    (B U : Node G (Fintype.card X))

def includes (s : List G) := s.all (D.member B.gens)

theorem includes_iff (s : List G) : B.includes D s ↔ listGroup s ≤ B.group := by
  rw [includes,List.all_eq_true,← B.generated,listGroup,closure_le]
  exact ⟨fun h _ hg => (D.member_iff _ _).mp (h _ hg),fun h _ hg => (D.member_iff _ _).mpr (h hg)⟩

def included : Decidable (B.group ≤ U.group) :=
  decidable_of_iff _ ((U.includes_iff D B.gens).trans (by rw [B.generated]))

def join : Node G (Fintype.card X) where
  group := B.group ⊔ U.group
  normal := inferInstance
  gens := D.reduce (B.gens ++ U.gens)
  generated := by rw [D.reduce_eq,listGroup_append,B.generated,U.generated]
  short := D.reduce_bound _

variable (s : List G) (hs : listGroup s = ⊤)

def grow (a : G) : Node G (Fintype.card X) where
  group := B.group ⊔ normalClosure {a}
  normal := inferInstance
  gens := D.reduce (B.gens ++ D.normal s [a])
  generated := by
    rw [D.reduce_eq,listGroup_append,B.generated,D.normal_eq hs]
    simp
  short := D.reduce_bound _

theorem grow_mem (a : G) : a ∈ (B.grow D s hs a).group :=
  (show normalClosure {a} ≤ (B.grow D s hs a).group from le_sup_right)
    (subset_normalClosure (Set.mem_singleton _))

theorem grow_le (a : G) {K : Subgroup G} [K.Normal] (h : B.group ≤ K) (ha : a ∈ K) :
    (B.grow D s hs a).group ≤ K :=
  sup_le h (normalClosure_le_normal (Set.singleton_subset_iff.mpr ha))

def derived : Node G (Fintype.card X) where
  group := ⁅U.group,U.group⁆
  normal := inferInstance
  gens := D.normal s (NormalList.commutators U.gens U.gens)
  generated := by
    have : (listGroup U.gens).Normal := U.generated.symm ▸ U.normal
    rw [D.normal_eq hs,NormalList.commutators_generate,U.generated]
  short := D.normal_bound _ _

end Node
end GI.Vector.Affine.Search
