module

public import GITheory.LogSquared.Positions.MoveCarry

@[expose] public section

/-!
# Five-letter certificates over a finite field or its algebraic closure
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
namespace Five
open GI.FiniteAlgebra Module GI.Abelian.Letters RankLayer
variable {a : ℕ} {G E V : Type} [Group G] [Field E] [AddCommGroup V] [Module E V]
    (π : G →* alternatingGroup (Fin a)) (hp : Surjective π)
    (e : Fin 5 ↪ Fin a) (H : Subgroup G) (he : H.map π = (embed e).range)

/-- The allowance is charged once for a leaf of dimension d. -/
def budget (d a : ℕ) : ℕ :=
  min d (Nat.clog 2 (d+1) * exponent * d / (a/5))

variable (K : Type) [Field K] [Finite K] [Algebra K E] [Algebra.IsIntegral K E]
    [Finite G] [Group.IsSolvable π.ker] [Group.IsPerfect H] [FiniteDimensional E V]
open Descent
include K hp he

theorem localized (ρ : LinearRight E G V) (main : CFSG) :
    ∃ n, ∃ D : Flag ρ H n, D.mass ρ H ≤ budget (finrank E V) a := by
    let b := finBasis E V
    let L := field K ρ b
    have : Finite L := finite_field K ρ b
    have : FiniteDimensional L (form b L) := Module.Finite.of_basis (b.restrictScalars L)
    let h : Defined ρ b L := defined ρ b K
    obtain ⟨n,A,hA⟩ := prescribed π hp e H he (localAction ρ b L h) main
    obtain ⟨D,hD⟩ := extension ρ b L h H A
    have ha : 5 ≤ a := by simpa using Fintype.card_le_of_injective e e.injective
    refine ⟨n,D,le_min (D.mass_le ρ H) (hD.trans ?_)⟩
    rw [Nat.le_div_iff_mul_le (by omega : 0 < a/5),mul_comm]
    rw [dimension b L] at hA
    exact hA

end Five
end Movement

end GI.LogSquared.Positions
end

