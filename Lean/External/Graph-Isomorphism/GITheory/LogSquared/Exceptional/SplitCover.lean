module

public import GITheory.LogSquared.Exceptional.SplitNodes
public import GITheory.LogSquared.Exceptional.Ambient

@[expose] public section

/-!
# Outer solvability for large split exceptional groups
-/

noncomputable section
namespace GI.LogSquared.Exceptional
open Subgroup GI.Geck.Bruhat GI.Height.OuterBudget.Opposite

open GI.Geck RootPairing GI.Simple

variable {ι : Type} {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] [P.IsReduced]
    {K : Type} [Field K] [Finite K]

theorem split_solvable (h : SplitType b) (hq : 5 < Nat.card K) :
    Group.IsSolvable (Outer (group b K)) := by
  obtain ⟨s⟩ := split_coloring h
  let _ := split_group_finite b K
  let _ : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  let _ : IsMulCommutative (splitDatum b K).H := diagonal_abelian s K
  obtain ⟨hs,hp,hn⟩ := split_sides s K hq
  exact ambient_outer (splitDatum b K) (split_bruhat b K) (group b K)
    (split_N_le b K) (split_X_le b K) (split_isPGroup b K (p := ringChar K))
    (split_torus_prime s K) (split_disjoint b K) (split_longest b K)
    (splitWeights s K) hs (fun _ => show 4 ≤ Nat.card K by omega) hp hn
    (splitCoordinates s K) (splitOppositeCoordinates s K (splitCoordinates s K))
    (split_thin K h) (split_descent K b) (split_generated b K)

theorem split_outer {T : Type} [Group T] [Finite T] (h : SplitExceptional.{0,0} T)
    (hl : 5^(248^2) < Nat.card T) : Group.IsSolvable (Outer T) := by
  obtain ⟨I,M,N,_,_,_,P,_,b,hb,K,_,_,p,hp,hk⟩ := h
  have hq : 5 < Nat.card K := by
    by_contra! hs
    have ho := Chevalley.order p hp (dimension b K).le (pow_one (Nat.card K)).symm.le
    rw [one_mul] at ho
    exact hl.not_ge (ho.trans ((Nat.pow_le_pow_left hs _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hb.size 2))))
  obtain ⟨s⟩ := split_coloring hb
  have ht : p.ker = ⊥ := le_bot_iff.mp (hk.trans (center_eq_bot s (by omega)).le)
  let e := MulEquiv.ofBijective p ⟨(MonoidHom.ker_eq_bot_iff p).mp ht,hp⟩
  have := split_solvable hb hq
  exact Group.isSolvable_of_surjective (f := (outerCongr e).toMonoidHom)
    (outerCongr e).surjective

end GI.LogSquared.Exceptional
end

