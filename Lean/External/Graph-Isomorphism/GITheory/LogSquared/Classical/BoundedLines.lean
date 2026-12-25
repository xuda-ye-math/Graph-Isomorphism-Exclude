module

public import GITheory.LogSquared.Classical.OuterLines

@[expose] public section

/-!
# Uniform bound for the entire fourth-power family

The central sections and flag concern the natural groups only.
The projective quotient may be identified by any surjection onto
the given simple group.
-/

namespace GI.LogSquared.Classical.Twist.Data
open GI.FiniteAlgebra Natural Module

variable {E K X : Type} [Field E] [Field K] [Algebra E K] [IsAlgClosed K]
    [AddCommGroup X] [Module E X] [FiniteDimensional E X]
    {G T : Type} [Group G] [Group.IsPerfect G] [Fintype G] [DecidableEq G]
    [Group T] [IsSimpleGroup T] [Finite T] {J : Subgroup (MulAut T)}
    {A : Type*} [MulAction G A] [Fintype A] [FaithfulSMul G A]
    {ℓ q a s c : ℕ} [Fact ℓ.Prime]

theorem Ladder.bounded (flag : Ladder.{0} A ℓ q a (MonoidHom.id G) s)
    (sg : CentralSections.{0} G) (ho : GI.Simple.OuterOrder.{0} c)
    (hℓ : (ℓ : K) ≠ 0) (hq : 0 < q) (ha : a ≤ 4) (hs : 20 ≤ s)
    (hn : 1 < Fintype.card A) (hc : Fintype.card A ≤ q^(2*s))
    (f : G →* T) (hf : Function.Surjective f) (hJ : GI.Simple.inner T ≤ J)
    (Q : ProjectiveRight E J X) (hi : Absolute K Q (toInner f hJ)) (hd : 2 ≤ finrank E X)
    {table : List G} (hall : ∀ g, g ∈ table) :
    SearchSpans (reader (sg.projective Q (toInner f hJ)) hall) A ∧
    Nonempty (Family (dualAction (squareRight (squareRight Q)))
      ((finrank E X)^(772 + 8*c))) := by
  have hτ := reader_spec (sg.projective Q (toInner f hJ)) hall
  obtain ⟨hr,hv⟩ := flag.search_bound sg hℓ hq ha hs hn hc Q _ hi hd _ hτ
  have hA := natural_volume hq hc (t := 1) (by decide) (by rw [Nat.mul_one]; exact hv)
  obtain ⟨D⟩ := search_family _ Q _ hτ hr (by omega)
  refine ⟨hr,⟨D.lines,D.size.trans ?_,D.rational,D.closed,D.spans⟩⟩
  rw [pow_add]
  exact Nat.mul_le_mul_left _ (index_budget f hJ ho hf hA)

end GI.LogSquared.Classical.Twist.Data
