module

public import GITheory.Group.Height.Outer.Geck.Bruhat.SplitData
public import GITheory.Group.Height.Outer.Geck.Bruhat.Action
public import GITheory.Group.Height.Outer.Geck.Line.Independent
public import GITheory.Group.Height.Outer.Geck.Positive.Longest

@[expose] public section

/-!
# The signed permutation action for the split datum

The Weyl action preserves root negation. The chamber criterion
identifies the stabilizer of the positive roots with the diagonal
subgroup. Lifting a longest element gives a conjugate opposite.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}

theorem weyl_neg_root (w : P.weylGroup) (i : ι) :
    P.weylGroupToPerm w (P.reflectionPerm i i) =
      P.reflectionPerm (P.weylGroupToPerm w i) (P.weylGroupToPerm w i) := by
  apply P.root.injective
  rw [← P.weylGroup_apply_root,P.root_reflectionPerm,P.reflection_apply_self,
    smul_neg,P.weylGroup_apply_root,P.root_reflectionPerm,P.reflection_apply_self]

variable [Fintype ι] [P.IsReduced] (b : P.Base) (K : Type*) [Field K]

theorem split_action : (splitDatum b K).ActionLaws where
  involutive := P.indexNeg.neg_neg
  sign := Base.IsPos.neg_iff_not b
  H_le := diagonal_le_monomial b K
  kernel n := by
    change P.weylGroupToPerm (weylHom b K n) = 1 ↔ n.val ∈ diagonal b K
    exact (map_eq_one_iff P.weylGroupToPerm (weylGroupToPerm_injective b)).trans
      (mem_diagonal_iff n).symm
  perm_neg n := weyl_neg_root (weylHom b K n)
  action n i := (frame b K i).conj_root n
  stabilizer n hp := (mem_diagonal_iff n).mpr (weyl_eq_one_of_pos b hp)

theorem split_longest :
    ∃ g ∈ group b K, conjSub g (splitDatum b K).U = (splitDatum b K).opposite := by
  obtain ⟨w,hw⟩ := exists_weyl_longest b
  obtain ⟨n,rfl⟩ := weylHom_surjective b K w
  let D := splitDatum b K
  exact ⟨n.val,monomial_le b K n.property,
    D.forgetSimple.sign_reversing (D.laws_of_action (split_action b K)) n hw⟩

end GI.Geck.Bruhat
end
