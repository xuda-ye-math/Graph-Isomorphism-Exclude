module

public import GITheory.LogSquared.Exceptional.FoldNodes

@[expose] public section

/-!
# A positive simple orbit determines a wall of the folded chamber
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

theorem walls : Walls (marked h D τ) := by
  let F := foldedDatum D τ
  refine ⟨?_,?_,?_,?_⟩
  · have ha := F.inside_action (folded_action D τ) F.roots le_rfl
    exact ⟨ha.involutive,ha.sign,ha.H_le,ha.kernel,ha.perm_neg,ha.action,ha.stabilizer⟩
  · intro j
    obtain ⟨i,rfl⟩ := label_onto D j
    exact (folded_pos_orb D τ i).mpr (Base.isPos_of_mem_support i.property)
  · intro j
    obtain ⟨i,rfl⟩ := label_onto D j
    change (marked h D τ).σ ((marked h D τ).rep (label D i)) (orb D i) =
      (foldedDatum D τ).neg (orb D i)
    rw [rep_act,orbitReflection_self h,folded_neg_orb]
  intro i j hj hn
  obtain ⟨i,rfl⟩ := label_onto D i
  obtain ⟨j,rfl⟩ := orb_surjective D j
  change (foldedDatum D τ).pos ((marked h D τ).σ ((marked h D τ).rep (label D i)) (orb D j))
  rw [rep_act,folded_pos_orb]
  exact orbitReflection_isPos h D i ((folded_pos_orb D τ j).mp hj)
    (fun he => hn ((orb_eq_iff D i j).mpr he))

theorem descent : Descent (marked h D τ) := by
  intro n hn
  let m : fixedN D τ := ⟨n.val.val,n.property⟩
  apply (fixedWeyl_eq_one D τ m).mp
  apply weyl_eq_one_of_simple_pos b
  intro i
  have hi : (foldedDatum D τ).pos ((foldedDatum D τ).σ m (orb D i)) := hn (label D i)
  rw [folded_σ_orb,folded_pos_orb,fixedPerm_apply] at hi
  exact hi

end Fold

end GI.LogSquared.Exceptional
end

