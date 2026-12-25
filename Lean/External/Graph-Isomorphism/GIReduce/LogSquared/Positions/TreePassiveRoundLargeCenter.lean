module

public import GIReduce.LogSquared.Positions.TreePassiveRoundSmallCore

@[expose] public section

/-!
# Solvable normal subgroups are central in irreducible images with a large simple quotient
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Function Subgroup GI.FiniteAlgebra Module
variable {B T E V : Type} [Group B] [Group T] [IsSimpleGroup T] [Finite T]
    [Field E] [AddCommGroup V] [Module E V] {J : Subgroup (V ≃ₗ[E] V)}
    {r : ℕ}

open Test
variable [Group.IsPerfect J] [Finite V] [Finite E]
    (f : J →* T) [Group.IsSolvable f.ker] (ho : Surjective f)
    (hi : Linear.Irreducible J.subtype) (hr : Nat.card V ≤ 2^r)
    (ht : r^2 < Simple.minIndex T)

include ho hi hr ht in
theorem large_center : f.ker ≤ center J := by
  let _ : FiniteDimensional E V := Module.Finite.of_finite
  have hj := wide_primitive f ho hi
    ((rank_bits E hr).trans_lt ((Nat.le_self_pow (by decide : 2 ≠ 0) r).trans_lt ht))
  let _ : Finite (V ≃ₗ[E] V) := Finite.of_injective
    (fun g : V ≃ₗ[E] V => (g : V → V)) (fun _ _ he => LinearEquiv.ext (congrFun he))
  obtain ⟨A,F,hA,hc,hF,h⟩ := Linear.Core.exists_for J
  have ha : A ≤ center J := abelian_central hj A
  have hs : Nat.card (F ⧸ center F) < Simple.minIndex T := by
    let _ : Field (scalars J) := (schur hi).toField
    let _ := scalar_finite (J := J)
    rw [Nat.card_congr (QuotientGroup.quotientMulEquivOfEq h.center_eq).toEquiv]
    exact (scalar_degree h hj).trans_lt ((Nat.pow_le_pow_left
      (rank_bits (scalars J) hr) 2).trans_lt ht)
  have hf : F ≤ center J := by
    apply small_core f ho F _ hs
    intro x hx
    rw [h.center_eq] at hx
    exact ha hx
  exact (h.solvable_le f.ker (le_centralizer_iff.mpr
    (hf.trans (center_le_centralizer _)))).trans ha

end Passive

end Mixed
end GI.LogSquared.Positions
end

