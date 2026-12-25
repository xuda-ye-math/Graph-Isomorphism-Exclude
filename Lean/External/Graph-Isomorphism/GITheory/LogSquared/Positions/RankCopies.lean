module

public import GITheory.LogSquared.Positions.RankLift

@[expose] public section

/-!
# Clifford multiplicities over the original finite field
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace RankLayer
open Module
open scoped GI.Linear
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]
    {J : Subgroup (V ≃ₗ[E] V)} {M : Subgroup (J ⧸ center J)}

abbrev action (N : Subgroup J) := J.subtype.comp N.subtype
abbrev algebra (N : Subgroup J) := Linear.Family.algebra (action N)

theorem constituent (N : Subgroup J) (S : Submodule (algebra N) V) (hs : IsAtom S) :
    Test.Constituent N (S.restrictScalars E) := by
  refine ⟨?_,?_,?_⟩
  · intro h
    apply hs.1
    apply Submodule.restrictScalars_injective E
    rwa [Submodule.restrictScalars_bot]
  · intro g hg x hx
    exact S.smul_mem (Linear.Family.op (action N) ⟨g,hg⟩) hx
  intro W hw hn ht
  obtain ⟨T,rfl⟩ := Linear.Clifford.invariant_algebra (σ := action N) W
    (fun g => ht _ g.property)
  have he : T = S := by
    by_contra h
    exact hn (by rw [hs.2 T (lt_of_le_of_ne (show T ≤ S from hw) h),Submodule.restrictScalars_bot])
  exact he.ge

variable [Finite V] [Finite E]

theorem dimension (N : Subgroup J) (S : Submodule (algebra N) V) {m : ℕ}
    (e : V ≃ₗ[algebra N] (Fin m → S)) :
    finrank E V = m * finrank E (S.restrictScalars E) := by
  let U := S.restrictScalars E
  have he : Nat.card V = Nat.card U ^ m := by
    rw [Nat.card_congr e.toEquiv,Nat.card_fun,Nat.card_fin]
    rfl
  let _ : FiniteDimensional E V := Module.Finite.of_finite
  rw [natCard_eq_pow_finrank (K := E) (V := V),
    natCard_eq_pow_finrank (K := E) (V := U),← pow_mul,mul_comm] at he
  exact (Nat.pow_right_injective (show 1 < Nat.card E from Finite.one_lt_card)) he

variable [M.Normal] [Group.IsPerfect J] (hj : Linear.Primitive J) (hn : MinimalNormal M)
include hj hn

theorem multiple (S : Submodule (algebra (fixed M)) V) (hs : IsAtom S)
    {m : ℕ} (e : V ≃ₗ[algebra (fixed M)] (Fin m → S)) : 2 ≤ m := by
  let U := S.restrictScalars E
  have hu := constituent (fixed M) S hs
  have hne : U ≠ ⊤ := by
    intro he
    apply fixed_reducible hj hn
    refine ⟨hj.1.nontrivial,fun W hw => ?_⟩
    by_cases hb : W = ⊥
    · exact Or.inl hb
    exact Or.inr (top_unique (he.symm.le.trans
      (hu.minimal W (le_top.trans he.symm.le) hb (fun a ha => hw ⟨a,ha⟩))))
  have h := hu.half hj.1 hne
  rw [dimension _ _ e] at h
  let _ : FiniteDimensional E V := Module.Finite.of_finite
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hu.nonzero
  exact Nat.le_of_mul_le_mul_right h (show 0 < finrank E U from finrank_pos)

end RankLayer

end GI.LogSquared.Positions
end

