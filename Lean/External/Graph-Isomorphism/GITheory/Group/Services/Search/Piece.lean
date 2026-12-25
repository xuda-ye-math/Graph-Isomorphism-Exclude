module

public import GITheory.Group.Services.Search.Domain
public import GITheory.Group.Services.Search.Hull

@[expose] public section

/-!
# Compact generators for a normal subgroup

The recursion produces either an abelian normal subgroup or a minimal
normal subgroup. Both kinds suffice to find a simple subnormal element.
-/

namespace GI.Service

open Subgroup

variable {G X : Type*} [Group G] {n : ℕ}

def liftList (S : Subgroup G) (l : List G) (h : listGroup l ≤ S) : List S :=
  l.attachWith (· ∈ S) fun _ hx => h (subset_closure hx)

theorem liftList_map (S : Subgroup G) (l : List G) (h : listGroup l ≤ S) :
    (liftList S l h).map S.subtype = l := by
  unfold liftList
  exact (List.attachWith_map_val (f := id) _).trans (List.map_id _)

theorem liftList_length (S : Subgroup G) (l : List G) (h : listGroup l ≤ S) :
    (liftList S l h).length = l.length := List.length_attachWith

theorem liftList_eq (S : Subgroup G) (l : List G) (h : listGroup l ≤ S) :
    listGroup (liftList S l h) = (listGroup l).subgroupOf S := by
  apply map_injective S.subtype_injective
  rw [← listGroup_map,liftList_map,map_subgroupOf_eq_of_le h]

def fullList (S : Subgroup G) (l : List G) (h : listGroup l = S) := liftList S l h.le

theorem fullList_eq (S : Subgroup G) (l : List G) (h : listGroup l = S) :
    listGroup (fullList S l h) = ⊤ := by
  rw [fullList,liftList_eq,h,subgroupOf_self]

structure Piece (G : Type*) [Group G] (n : ℕ) where
  sub : Subgroup G
  normal : sub.Normal
  ne : sub ≠ ⊥
  kind : IsMulCommutative sub ∨ @MinimalNormal G _ sub normal
  gens : List G
  generated : listGroup gens = sub
  length : gens.length ≤ n ^ 2

attribute [instance] Piece.normal

def Piece.abelian [DecidableEq G] (A : Piece G n) :=
  (NormalList.commutators A.gens A.gens).all fun g => decide (g = 1)

theorem Piece.abelian_iff [DecidableEq G] (A : Piece G n) :
    A.abelian ↔ IsMulCommutative A.sub := by
  have : (listGroup A.gens).Normal := A.generated.symm ▸ A.normal
  rw [← le_centralizer_iff_isMulCommutative,← commutator_eq_bot_iff_le_centralizer,
    ← A.generated,← NormalList.commutators_generate,normalClosure_eq_bot_iff]
  simp [abelian,Set.subset_def]

namespace Domain

variable [Fintype X] [DecidableEq X] [DecidableEq G] (D : Domain G X)

def minimal {N : Subgroup G} [N.Normal] (l : List G) (he : listGroup l = N)
    (hn : MinimalNormal N) : Piece G (Fintype.card X) where
  sub := N
  normal := inferInstance
  ne := hn.nontrivial
  kind := Or.inr hn
  gens := D.reduce l
  generated := (D.reduce_eq l).trans he
  length := D.reduce_bound l

def grow (s : List G) {S : Subgroup G} (A : Piece S n) :=
  D.normal s (A.gens.map S.subtype)

theorem grow_eq {s : List G} (hs : listGroup s = ⊤) {S : Subgroup G} (A : Piece S n) :
    listGroup (D.grow s A) = hull A.sub := by
  rw [grow,D.normal_eq hs]
  have he : listGroup (A.gens.map S.subtype) = A.sub.map S.subtype := by
    rw [listGroup_map,A.generated]
  apply le_antisymm
  · apply normalClosure_mono
    rw [← he]
    exact subset_closure
  · apply normalClosure_le_normal
    rw [← he]
    change listGroup _ ≤ _
    exact (closure_le _).mpr subset_normalClosure

end Domain

end GI.Service
