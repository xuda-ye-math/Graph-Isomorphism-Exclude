module

public import GITheory.Group.Height.Outer.Geck.Small.Split

@[expose] public section

/-!
# A split group order bound using the positive half of the roots

Root negation pairs positive and negative labels. The two copies of
the positive chart in a Bruhat cell therefore contribute at most one
field parameter per root in total. The torus contributes at most one
more, and the Weyl action is counted by all functions on the labels.
-/

namespace GI.Geck.Bruhat

open RootPairing Subgroup

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] [P.IsReduced]

omit [P.IsReduced] in
theorem positive_card_twice (b : P.Base) :
    Nat.card {i // b.IsPos i} + Nat.card {i // b.IsPos i} = Nat.card ι := by
  classical
  let e : Equiv.Perm ι := ⟨fun i => P.reflectionPerm i i,fun i => P.reflectionPerm i i,
    P.indexNeg.neg_neg,P.indexNeg.neg_neg⟩
  have hn : Nat.card {i // b.IsPos i} = Nat.card {i // ¬ b.IsPos i} := by
    apply Nat.card_congr (e.subtypeEquiv ?_)
    intro i
    change b.IsPos i ↔ ¬ b.IsPos (P.reflectionPerm i i)
    exact ((not_congr (Base.IsPos.neg_iff_not b i)).trans not_not).symm
  have ht := Nat.card_congr (Equiv.sumCompl b.IsPos)
  rwa [Nat.card_sum,← hn] at ht

theorem split_order (s : Coloring b) (K : Type*) [Field K] [Finite K] :
    Nat.card (group b K) ≤ Nat.card K ^ (2 * Nat.card ι) * Nat.card ι ^ Nat.card ι := by
  let _ := split_group_finite b K
  let D := splitDatum b K
  let R := D.restrict (group b K) (split_N_le b K)
  have hl := D.restrict_laws (split_bruhat b K) (group b K) (split_N_le b K) (split_X_le b K)
  have hg := D.restrict_generated (group b K) (split_N_le b K) (split_X_le b K)
    (split_generated b K)
  have hu : Nat.card R.U ≤ Nat.card K ^ Nat.card {i // b.IsPos i} := by
    rw [show R.U = _ from D.restrict_U _ (split_N_le b K) (split_X_le b K),
      Nat.card_congr (subgroupOfEquivOfLe (D.U_le _ (split_X_le b K))).toEquiv]
    have hi := Nat.card_le_card_of_injective _ (upperMap_injective b K)
    rwa [Nat.card_fun] at hi
  have ht : Nat.card R.H ≤ Nat.card K ^ Nat.card ι := by
    have hle : D.H ≤ group b K := (split_bruhat b K).H_le.trans (split_N_le b K)
    rw [show R.H = _ from D.restrict_H _ (split_N_le b K),
      Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv]
    exact split_torus_order s K
  have hc := R.cell_order (R.cells hl hg) (fun t => (hl.kernel t).mp)
  refine hc.trans ((Nat.mul_le_mul (Nat.mul_le_mul hu (Nat.mul_le_mul_right _ ht)) hu).trans ?_)
  rw [show 2 * Nat.card ι = Nat.card {i // b.IsPos i} + Nat.card ι +
      Nat.card {i // b.IsPos i} by have := positive_card_twice b; omega,pow_add,pow_add]
  exact le_of_eq (by ring)

theorem split_order_of_size (s : Coloring b) {K : Type*} [Field K] [Finite K] {q n : ℕ}
    (hk : Nat.card K ≤ q) (hi : Nat.card ι ≤ n) (hn : 0 < n) :
    Nat.card (group b K) ≤ q ^ (2*n) * n^n := by
  have hq : 0 < q := Nat.card_pos.trans_le hk
  exact (split_order s K).trans (Nat.mul_le_mul
    ((Nat.pow_le_pow_left hk _).trans (Nat.pow_le_pow_right hq (Nat.mul_le_mul_left _ hi)))
    ((Nat.pow_le_pow_left hi _).trans (Nat.pow_le_pow_right hn hi)))

end GI.Geck.Bruhat
