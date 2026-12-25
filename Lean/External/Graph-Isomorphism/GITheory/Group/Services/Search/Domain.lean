module

public import GITheory.Group.Maps.Derived
public import GITheory.Group.Sift.Pointwise
public import GITheory.Group.Coset

@[expose] public section

/-!
# A numbered faithful domain and its standard group operations
-/

namespace GI.Service

variable {G X : Type*} [Group G]

structure Domain (G X : Type*) [Group G] where
  ρ : RightAction G X
  faithful : Function.Injective ρ.toPerm
  points : List X
  covers : ∀ x, x ∈ points
  nodup : points.Nodup

namespace Domain

variable (D : Domain G X)

def restrict (A : Subgroup G) : Domain A X where
  ρ := D.ρ.comap A.subtype
  faithful := D.faithful.comp A.subtype_injective
  points := D.points
  covers := D.covers
  nodup := D.nodup

theorem base (l : List X) (A : Subgroup G) : Sift.IsBase D.ρ (l ++ D.points) A :=
  Sift.isBase_of_faithful _ D.faithful _ (fun x => List.mem_append_right _ (D.covers x)) A

variable [Fintype X] [DecidableEq X]

theorem length : D.points.length = Fintype.card X := by
  rw [← List.toFinset_card_of_nodup D.nodup,show D.points.toFinset = Finset.univ from
    Finset.eq_univ_of_forall (fun x => List.mem_toFinset.mpr (D.covers x)),Finset.card_univ]

def pointwise (l : List X) (s : List G) := Sift.fastPointwise D.ρ l D.points s

theorem pointwise_iff (l : List X) (s : List G) (g : G) :
    g ∈ listGroup (D.pointwise l s) ↔ g ∈ listGroup s ∧ ∀ x ∈ l, D.ρ.act x g = x :=
  Sift.fastPointwise_correct _ _ _ (D.base _ _) _

variable [DecidableEq G]

def member := Sift.fastMember D.ρ D.points

theorem member_iff (s : List G) (g : G) : D.member s g ↔ g ∈ listGroup s :=
  Sift.fastMember_correct _ D.faithful _ D.covers s g

def reduce := compressWith D.member

theorem reduce_eq (s : List G) : listGroup (D.reduce s) = listGroup s :=
  (Sift.fastCompress_correct _ D.faithful _ D.covers s).1

theorem reduce_bound (s : List G) : (D.reduce s).length ≤ (Fintype.card X)^2 := by
  rw [pow_two,← Nat.card_eq_fintype_card]
  exact (Sift.fastCompress_correct _ D.faithful _ D.covers s).2

def fix (x : X) (s : List G) := D.reduce (Sift.stabilizerList D.ρ x s)

theorem fix_eq (x : X) (s : List G) :
    listGroup (D.fix x s) = listGroup s ⊓ D.ρ.stabilizer x :=
  (D.reduce_eq _).trans (Sift.stabilizerList_correct _ _ _)

def normal (ambient s : List G) := NormalList.compute D.ρ D.points ambient s

theorem normal_eq {ambient : List G} (hg : listGroup ambient = ⊤) (s : List G) :
    listGroup (D.normal ambient s) = Subgroup.normalClosure {g | g ∈ s} :=
  NormalList.correct _ _ _ _ D.faithful D.covers hg

theorem normal_bound (ambient s : List G) :
    (D.normal ambient s).length ≤ (Fintype.card X)^2 := by
  rw [pow_two,← Nat.card_eq_fintype_card]
  exact NormalList.length_le _ _ _ _ D.faithful D.covers _

end Domain
end GI.Service
