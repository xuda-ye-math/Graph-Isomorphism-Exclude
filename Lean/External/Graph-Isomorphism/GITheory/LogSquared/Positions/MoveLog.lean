module

public import GITheory.LogSquared.Positions.MoveExtend

@[expose] public section

/-!
# The logarithmic rank estimate over algebraic extensions
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
namespace Descent
open GI.FiniteAlgebra Module
variable {K E G V : Type} [Group G] [Field K] [Field E] [Algebra K E]
    [AddCommGroup V] [Module E V] (ρ : LinearRight E G V)

open RankLayer

theorem finite_rank [Finite E] [FiniteDimensional E V] (main : CFSG)
    (hi : Test.Irreducible ρ) {J : Type} [Fintype J] {T : J → Type}
    [∀ j, Group (T j)] [∀ j, Finite (T j)] [∀ j, IsSimpleGroup (T j)]
    [∀ j, Group.IsPerfect (T j)] (p : G →* ∀ j, T j) (hp : Surjective p)
    (hk : ρ.vectors.toPerm.ker ≤ p.ker) :
    Fintype.card J ≤ Nat.clog 2 (finrank E V) * exponent := by
  cases subsingleton_or_nontrivial V with
  | inl _ =>
    have hz : finrank E V = 0 := finrank_zero_of_subsingleton
    have ht := (LayerCharge.linear ρ main p hp hk).1
    rw [hz,mul_zero] at ht
    exact ht.trans (Nat.zero_le _)
  | inr _ =>
    have : Finite V := Module.finite_of_finite E
    obtain ⟨q,hq,_⟩ := Simple.descend_range (Test.matrix ρ) p hp ((Test.matrix_ker ρ).le.trans hk)
    exact RankLayer.count (joint main (Test.image_irreducible ρ hi) q hq)

variable (K) [Finite K] [Algebra.IsIntegral K E] [FiniteDimensional E V] [Finite G]
include K

theorem log_count (main : CFSG) (hi : Test.Irreducible ρ)
    {J : Type} [Fintype J] {T : J → Type}
    [∀ j, Group (T j)] [∀ j, Finite (T j)] [∀ j, IsSimpleGroup (T j)]
    [∀ j, Group.IsPerfect (T j)] (p : G →* ∀ j, T j) (hp : Surjective p)
    (hk : ρ.vectors.toPerm.ker ≤ p.ker) :
    Fintype.card J ≤ Nat.clog 2 (finrank E V) * exponent := by
  let b := finBasis E V
  let L := field K ρ b
  have : Finite L := finite_field K ρ b
  have : FiniteDimensional L (form b L) := Module.Finite.of_basis (b.restrictScalars L)
  let h : Defined ρ b L := defined ρ b K
  rw [← dimension b L]
  exact finite_rank _ main (irreducible ρ b L h hi) p hp ((same_kernel ρ b L h).le.trans hk)

end Descent
end Movement

end GI.LogSquared.Positions
end

