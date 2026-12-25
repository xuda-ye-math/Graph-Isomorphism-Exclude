module

public import GITheory.LogSquared.Classical.BoundedLines
public import GITheory.FPT.Outer

@[expose] public section

/-!
# Instantiating the elementary outer-order theorem

This is a local coordinate theorem. It uses exactly the same
classification premise as the graph application.
-/

namespace GI.LogSquared.Classical.Twist.Data
open GI.FiniteAlgebra Natural Module

variable {E K X : Type} [Field E] [Field K] [Algebra E K] [IsAlgClosed K]
    [AddCommGroup X] [Module E X] [FiniteDimensional E X]
    {G T : Type} [Group G] [Group.IsPerfect G] [Fintype G] [DecidableEq G]
    [Group T] [IsSimpleGroup T] [Finite T] {J : Subgroup (MulAut T)}
    {A : Type*} [MulAction G A] [Fintype A] [FaithfulSMul G A]
    {ℓ q a s : ℕ} [Fact ℓ.Prime]

theorem Ladder.of_cfsg (main : GI.CFSG) (flag : Ladder.{0} A ℓ q a (MonoidHom.id G) s)
    (sg : CentralSections.{0} G)
    (hℓ : (ℓ : K) ≠ 0) (hq : 0 < q) (ha : a ≤ 4) (hs : 20 ≤ s)
    (hn : 1 < Fintype.card A) (hc : Fintype.card A ≤ q^(2*s))
    (f : G →* T) (hf : Function.Surjective f) (hJ : GI.Simple.inner T ≤ J)
    (Q : ProjectiveRight E J X) (hi : Absolute K Q (toInner f hJ)) (hd : 2 ≤ finrank E X)
    {table : List G} (hall : ∀ g, g ∈ table) :
    SearchSpans (reader (sg.projective Q (toInner f hJ)) hall) A ∧
    Nonempty (Family (dualAction (squareRight (squareRight Q)))
      ((finrank E X)^(772 + 8*GI.CFSG.Scale.outerPower))) :=
  flag.bounded sg main.outer_order hℓ hq ha hs hn hc f hf hJ Q hi hd hall

end GI.LogSquared.Classical.Twist.Data
