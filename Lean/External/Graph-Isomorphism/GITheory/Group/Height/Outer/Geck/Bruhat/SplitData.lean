module

public import GITheory.Group.Height.Outer.Geck.Bruhat.Basic
public import GITheory.Group.Height.Outer.Geck.Line.Basic

@[expose] public section

/-!
# Bruhat data of a split Geck group

The root labels are the roots of the given pairing, the Weyl
representatives are the signed monomial matrices and the torus
is the kernel of their Weyl action.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} [Fintype ι] [P.IsReduced]

def splitDatum (b : P.Base) (K : Type*) [Field K] : Datum (Rep b K) ι where
  pos := b.IsPos
  neg i := P.reflectionPerm i i
  simple := b.support
  X j := (frame b K j).root
  N := monomial b K
  H := diagonal b K
  σ := P.weylGroupToPerm.comp (weylHom b K)
  rep i := ⟨weyl i 1,weyl_one_mem_monomial i⟩

variable (b : P.Base) (K : Type*) [Field K]

theorem split_X (i : ι) : (splitDatum b K).X i = (frame b K i).root := rfl

theorem split_X_le (i : ι) : (splitDatum b K).X i ≤ group b K :=
  (frame b K i).root_le

theorem split_N_le : (splitDatum b K).N ≤ group b K := monomial_le b K

theorem split_rep (i : b.support) : (splitDatum b K).rep i =
    (⟨weyl i 1,weyl_one_mem_monomial i⟩ : monomial b K) := rfl

theorem split_permutation (g : monomial b K) :
    (splitDatum b K).σ g = P.weylGroupToPerm (weylHom b K g) := rfl

theorem split_reflection (i : b.support) :
    (splitDatum b K).σ ((splitDatum b K).rep i) = P.reflectionPerm i := by
  rw [split_rep,split_permutation,weylHom_weyl,ofIdx_perm]

end GI.Geck.Bruhat
end
