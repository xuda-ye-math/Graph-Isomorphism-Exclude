module

public import GIReduce.Abelian.Heavy.Central.Generators

@[expose] public section

/-!
# Preparing the displayed simple projections

Use the accepted preimage as a new permutation cover, with the
original denominator viewed inside it. All data are computed from the
two input lists, independently of any choice of quotient model.
-/

namespace GI.Abelian.Heavy.Compute.Central

open GI.Height.Compute GI.Service GI.Vector.Affine.Search Subgroup Function

variable {G K X : Type} [Group G] [Group K] [Finite K] [Fintype X]
  [DecidableEq X] [DecidableEq G] (D : Domain G X) (s : List G)
  (hs : listGroup s = ⊤) (A W : Node G (Fintype.card X))

theorem run_above (he : run D s hs A = some W) : A.group ≤ W.group := by
  unfold run at he
  split at he
  · contradiction
  · dsimp only at he
    split at he
    · cases he
      exact recover_above _ _ _ _ _ _ _
    · contradiction

def setup (ha : A.group ≤ W.group) : Board G X where
  domain := D
  A := A.group
  W := W.group
  gens := full W
  generated := generated W
  factors := enumerate (D.restrict W.group) (full W) (generated W)
    ((QuotientGroup.mk' A.group).comp W.group.subtype) (inside A W ha) (by
      ext w
      exact (QuotientGroup.eq_one_iff w.val).symm)

variable (t : List G)

def prepare : Option (Board G X) :=
  let B := base D s hs t
  match he : run D s hs B with
  | none => none
  | some U => some (setup D B U (run_above D s hs B U he))

theorem prepared {π : G →* K} {E : Subgroup K} [E.Normal] (onto : Surjective π)
    (kernel : listGroup t = π.ker) (accept : Accept E) :
    ∃ F, prepare D s hs t = some F ∧ F.A = π.ker ∧ F.W = E.comap π := by
  have hk := base_eq D s hs t kernel
  obtain ⟨U, hu, hw⟩ := complete D s hs _ onto hk accept
  refine ⟨setup D _ U (run_above D s hs _ U hu), ?_, hk.symm, hw⟩
  unfold prepare
  dsimp only
  split
  · rename_i he
    rw [hu] at he
    contradiction
  · rename_i V hv
    cases Option.some.inj (hv.symm.trans hu)
    rfl

end GI.Abelian.Heavy.Compute.Central
