module

public import GITheory.Group.Services.Search.OrbitKernel

@[expose] public section

/-!
# Updating generators and lifts on removing a point

For A = K ∩ Gₓ the new generators come from a stabilizer computation
in K. Generators for the denominator come from the same computation
in B. Both lists have length at most the square of the original degree.
-/

namespace GI.Service

open Subgroup

variable {G T X : Type} [Group G] [Group T]

def Exposure.promote {φ : G →* T} {A : Subgroup G} {m n : ℕ}
    (E : Exposure (φ.comp A.subtype) m) (h : m ≤ n) : Exposure φ n where
  X := E.X
  fintype := E.fintype
  eq := E.eq
  degree := E.degree.trans h
  points := E.points
  covers := E.covers
  nodup := E.nodup
  A := E.A
  nontrivial := E.nontrivial
  gens := E.gens
  generated := E.generated
  length := E.length.trans (Nat.pow_le_pow_left h _)
  lift a := (E.lift a).val
  correct := E.correct

namespace Domain

variable [DecidableEq X] (D : Domain G X) (φ : G →* T) (x : X)

def puncturedKernel : Domain (D.fixedKernel φ x) {y // y ≠ x} :=
  (D.restrict (D.fixedKernel φ x)).remove (fun y => y = x) (by
    rintro g _ rfl
    exact g.property.2)

variable [Fintype X] [DecidableEq G] (t : List G) (ht : listGroup t = φ.ker)

include ht in
theorem denominator_le : listGroup (D.fix x t) ≤ D.fixedKernel φ x := by
  rw [D.fix_eq,ht]
  exact inf_le_inf_right _ (D.ker_le_orbitKernel φ)

def denominator := liftList (D.fixedKernel φ x) (D.fix x t) (D.denominator_le φ x t ht)

theorem denominator_eq :
    listGroup (D.denominator φ x t ht) = (φ.comp (D.fixedKernel φ x).subtype).ker := by
  rw [denominator,liftList_eq,D.fix_eq,ht]
  ext g
  rw [mem_subgroupOf,mem_inf,and_iff_left
    (show g.val ∈ D.ρ.stabilizer x from g.property.2)]
  rfl

theorem denominator_length :
    (D.denominator φ x t ht).length ≤ Fintype.card X ^ 2 := by
  rw [denominator,liftList_length]
  exact D.reduce_bound _

end Domain
end GI.Service
