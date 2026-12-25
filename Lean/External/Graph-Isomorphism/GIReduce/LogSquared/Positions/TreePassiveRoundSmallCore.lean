module

public import GIReduce.LogSquared.Positions.TreePassiveRoundTinyAction

@[expose] public section

/-!
# Centralize the class-two core through its small quotient by the center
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

theorem small_core [Group.IsPerfect B] (f : B →* T) [Group.IsSolvable f.ker]
    (ho : Surjective f) (F : Subgroup B) [F.Normal] [Finite B]
    (hc : ∀ x ∈ center F, x.val ∈ center B)
    (hs : Nat.card (F ⧸ center F) < Simple.minIndex T) : F ≤ center B := by
  let g : B →* MulAut F := MulAut.conjNormal
  let u := (Linear.Aut.project F).comp g
  have hu (x : B) := tiny_action f ho ((MulAut.toPerm _).comp u) hs x
  have hk : ⁅(⊤ : Subgroup B),F⁆ ≤ center B := by
    apply commutator_le.mpr
    intro x _ y hy
    let z : F := ⟨y,hy⟩
    have he : (↑(g x z) : F ⧸ center F) = ↑z :=
      congrArg (fun a : Equiv.Perm (F ⧸ center F) => a ↑z) (hu x)
    have hz := hc _ (QuotientGroup.eq_iff_div_mem.mp he)
    change x*y*x⁻¹/y ∈ center B at hz
    rwa [commutatorElement_def,← div_eq_mul_inv]
  have he := commutator_eq_bot_iff_le_centralizer.mp (perfect_commutator ⊤ F hk)
  exact fun y hy => mem_center_iff.mpr fun x =>
    (mem_centralizer_iff.mp (he (mem_top x)) y hy).symm

theorem rank_bits (K : Type) [Field K] [Finite K] [Module K V] [Finite V]
    (h : Nat.card V ≤ 2^r) : finrank K V ≤ r := by
  let _ : Module.Finite K V := Module.Finite.of_finite
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [Module.natCard_eq_pow_finrank (K := K) (V := V)] at h
  exact (Nat.pow_le_pow_left (show 2 ≤ Nat.card K from Finite.one_lt_card) _).trans h

end Passive

end Mixed
end GI.LogSquared.Positions
end

