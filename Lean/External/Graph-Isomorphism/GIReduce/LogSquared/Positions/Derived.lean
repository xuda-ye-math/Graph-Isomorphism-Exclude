module

public import GITheory.LogSquared.Positions.Stabilizers
public import GIReduce.Algebra.Finite.Affine.Add

@[expose] public section

/-!
# Computing terminal derived generators and merging them in the original group
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

open GI.Service GI.FiniteAlgebra.Transport
namespace Terminal
variable {G X : Type} [Group G] [DecidableEq G] [Fintype X] [DecidableEq X]
    (D : Domain G X)

def derive (S : Subgroup G) (s : List G) (hs : listGroup s = S) :=
  let D' := D.restrict S
  (NormalList.derived D'.ρ D'.points (asMembers S s hs) (Fintype.card X^2)).map S.subtype

theorem derive_eq (S : Subgroup G) (s : List G) (hs : listGroup s = S) :
    listGroup (derive D S s hs) = last S (Fintype.card X^2) := by
  let D' := D.restrict S
  exact (listGroup_map _ _).trans (congrArg (fun K : Subgroup S => K.map S.subtype)
    (NormalList.derived_correct D'.ρ D'.points _ D'.faithful D'.covers
      (asMembers_generated S s hs) _))

theorem derive_size (S : Subgroup G) (s : List G) (hs : listGroup s = S) :
    (derive D S s hs).length ≤ Fintype.card X^2 := by
  let D' := D.restrict S
  rw [derive,List.length_map,pow_two,← Nat.card_eq_fintype_card]
  exact NormalList.derived_length D'.ρ D'.points _ D'.faithful D'.covers _

variable {M : Type} (f : M → List G)

def merge : List M → List G
  | [] => []
  | m :: l => D.reduce (f m ++ merge l)

theorem merge_bound (l : List M) : (merge D f l).length ≤ Fintype.card X^2 := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons _ _ => exact D.reduce_bound _

theorem merge_eq (l : List M) :
    listGroup (merge D f l) = ⨆ x ∈ l, listGroup (f x) := by
  induction l with
  | nil => simp [merge,listGroup]
  | cons m l ih =>
    rw [merge,D.reduce_eq,listGroup_append,ih]
    simp [List.mem_cons,iSup_or,iSup_sup_eq]

end Terminal

end GI.LogSquared.Positions
end

