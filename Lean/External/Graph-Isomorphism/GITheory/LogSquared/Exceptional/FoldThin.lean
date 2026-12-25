module

public import GITheory.LogSquared.Exceptional.NoTwins
public import GITheory.LogSquared.Exceptional.FoldWalls

@[expose] public section

/-!
# The folded node action still has small valency classes
-/

noncomputable section
namespace GI.LogSquared.Exceptional
open Subgroup GI.Geck.Bruhat GI.Height.OuterBudget.Opposite

namespace Fold
open GI.Geck RootPairing
variable {ι : Type} {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} [Fintype ι] [P.IsReduced] {b : P.Base}
    {K : Type} [Field K] [Finite K] {e : ℕ}
    (h : TwistedType b e) (D : Diagram b) (τ : RingAut K)

variable (hf : ∀ i : b.support, D.base i = i)
include hf

omit [P.IsReduced] in
theorem singleton (i : b.support) (j : ι) : orb D j = orb D i ↔ j = i.val := by
  constructor
  · intro he
    obtain ⟨n,rfl⟩ := (mem_orbit_iff D i j).mp ((orb_eq_iff D i j).mp he)
    clear he
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,ih]
      exact congrArg Subtype.val (hf i)
  exact fun e => congrArg _ e

include h in
theorem trivial_reflection (i : b.support) (j : ι) :
    P.weylGroupToPerm (orbitReflection D i) j = P.reflectionPerm i j := by
  have he : ∀ k, k ∈ [i.val] ↔ k ∈ orbit D i := fun k => by
    rw [List.mem_singleton,← singleton D hf i,orb_eq_iff]
  rw [orbitReflection_eq_prod h D i (by simp : [i.val].Nodup) he,
    List.map_singleton,List.prod_singleton,ofIdx_perm]

theorem trivial_thin : Thin (marked h D τ) := by
  have hi : Function.Injective (label D) := fun i j he =>
    Subtype.ext ((singleton D hf j i).mp (congrArg Subtype.val he))
  let f := Equiv.ofBijective (label D) ⟨hi,label_onto D⟩
  apply thin_equiv (marked h D τ) f _ (thin_twisted h)
  intro i j
  apply and_congr (not_congr f.injective.eq_iff).symm
  change b.cartanMatrix i j ≠ 0 ↔
    (marked h D τ).σ ((marked h D τ).rep (label D j)) (orb D i) ≠ orb D i
  rw [rep_act,trivial_reflection h D hf]
  exact (moves i j).symm.trans (not_congr (singleton D hf i _)).symm

omit hf in
theorem thin : Thin (marked h D τ) := by
  by_cases hfix : ∀ i : b.support, D.base i = i
  · exact trivial_thin h D τ hfix
  push Not at hfix
  obtain ⟨i,hi⟩ := hfix
  apply thin_of_small
  change Nat.card (labels D) ≤ 4
  rcases h with ⟨ha,_⟩|⟨ha,_⟩
  · apply (Nat.card_le_card_of_surjective _ (label_onto D)).trans
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,ha.rank]
  exact e6_small D ha i hi

end Fold

end GI.LogSquared.Exceptional
end

