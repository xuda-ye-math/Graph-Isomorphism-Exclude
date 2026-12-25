module

public import GIReduce.Vector.Homogeneous.Quartic.Split.Full

@[expose] public section

/-!
# A bounded denominator response

The list size is guaranteed independently of correctness. Only a
successful regular probe needs to generate the entire invisible kernel.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Relative

open GI.FiniteAlgebra GI.Abelian GI.FiniteAlgebra.Transport GI.Vector.Homogeneous.Split
open Module

variable {p d n u w t : ℕ} [Fact p.Prime] {P I : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (A : Relative N u w t) (S : System A.linear A.top.ker I)

variable (o : I)

structure Relations where
  generators : List (A.fix S o)
  short : generators.length ≤ Nat.card P * Nat.card P

def Relations.Good (r : A.Relations S o) : Prop :=
  listGroup r.generators = (A.jointCover S o).ker

def clipRelations (r : List (A.fix S o)) : A.Relations S o where
  generators := r.take (Fintype.card P * Fintype.card P)
  short := by
    rw [List.length_take,Nat.card_eq_fintype_card]
    exact min_le_left _ _

theorem clipRelations_eq (r : List (A.fix S o)) (h : r.length ≤ Nat.card P * Nat.card P) :
    (A.clipRelations S o r).generators = r := by
  rw [Nat.card_eq_fintype_card] at h
  exact List.take_of_length_le h

end GI.Vector.Homogeneous.Relative
