module

public import GITheory.LogSquared.Classical.ClassifiedLines

@[expose] public section

/-!
# Fourth powers for natural matrix groups

Use the same column-vector action in the flag and in the faithful
permutation degree estimate. A quotient need not act faithfully on
these vectors.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module GI.FiniteAlgebra Natural
open scoped MatrixGroups

variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (H : Subgroup (GL ι F))

theorem natural_faithful : FaithfulSMul H (ι → F) := by
  constructor
  intro x y h
  apply Subtype.ext
  apply Matrix.GeneralLinearGroup.toLin.injective
  apply Units.ext
  exact LinearMap.ext h

variable [Fintype F] [Group.IsPerfect H] [Fintype H] [DecidableEq H]
    {E K X : Type} [Field E] [Field K] [Algebra E K] [IsAlgClosed K]
    [AddCommGroup X] [Module E X] [FiniteDimensional E X]
    {T : Type} [Group T] [IsSimpleGroup T] [Finite T] {J : Subgroup (MulAut T)}
    {ℓ q a s : ℕ} [Fact ℓ.Prime]

theorem matrix_family (main : GI.CFSG)
    (flag : Ladder.{0} (ι → F) ℓ q a (MonoidHom.id H) s) (sg : CentralSections.{0} H)
    (hℓ : (ℓ : K) ≠ 0) (hq : 0 < q) (ha : a ≤ 4) (hs : 20 ≤ s)
    (hn : Fintype.card ι = s) (hc : Nat.card F ≤ q^2)
    (f : H →* T) (hf : Function.Surjective f) (hJ : GI.Simple.inner T ≤ J)
    (Q : ProjectiveRight E J X) (hi : Absolute K Q (toInner f hJ)) (hd : 2 ≤ finrank E X)
    {table : List H} (hall : ∀ g, g ∈ table) :
    SearchSpans (reader (sg.projective Q (toInner f hJ)) hall) (ι → F) ∧
    Nonempty (Family (dualAction (squareRight (squareRight Q)))
      ((finrank E X)^(772 + 8*GI.CFSG.Scale.outerPower))) := by
  have : FaithfulSMul H (ι → F) := natural_faithful H
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  apply flag.of_cfsg main sg hℓ hq ha hs _ _ f hf hJ Q hi hd hall
  · exact Fintype.one_lt_card
  rw [Fintype.card_fun,hn,← Nat.card_eq_fintype_card,pow_mul]
  exact Nat.pow_le_pow_left hc _

end GI.LogSquared.Classical.Twist.Data
