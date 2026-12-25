module

public import GIReduce.LogSquared.Positions.TreeDualLinearField
public import GITheory.Group.Height.Outer.Order.Classified

@[expose] public section

/-!
# Outer classes in the field of a large classical presentation
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear

open Module GI.Simple GI.LogSquared.Models GI.Height.OuterBudget Matrix
open scoped MatrixGroups
variable {T F : Type} [Group T] [Field F] [Finite F]
    [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] {n : ℕ}

omit [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] in
theorem linear_outer (hn : 20 ≤ n) (e : PSL(n,F) ≃* T) :
    Nat.card (Outer T) ≤ Nat.card F ^ 40 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3,by omega⟩
  rw [← Nat.card_congr (outerCongr e).toEquiv]
  exact linear_field.trans (Nat.pow_le_pow_right Nat.card_pos (by decide))

theorem unitary_outer [StarRing F] (hn : 20 ≤ n) (hu : ∃ z : F, star z ≠ z)
    (e : (specialUnitaryGroup (Fin n) F ⧸ center (specialUnitaryGroup (Fin n) F)) ≃* T) :
    Nat.card (Outer T) ≤ Nat.card F ^ 40 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3,by omega⟩
  obtain ⟨z,hz⟩ := hu
  obtain ⟨q,hq,hk⟩ := GI.Height.OuterBudget.Unitary.cover_exact (n := m) hz e
  refine (GI.Height.OuterBudget.Unitary.outer_count q hq hk.le hz).trans ?_
  have h : 2 ≤ Nat.card F := Finite.one_lt_card
  calc
    _ ≤ Nat.card F^2 * (Nat.card F * Nat.card F) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
    _ = Nat.card F ^ 4 := by ring
    _ ≤ _ := Nat.pow_le_pow_right Nat.card_pos (by decide)

open GI.Symplectic in
theorem symplectic_outer (hn : 20 ≤ 2*n)
    (e : (symplecticGroup (Fin n) F ⧸ center (symplecticGroup (Fin n) F)) ≃* T) :
    Nat.card (Outer T) ≤ Nat.card F ^ 40 := by
  let p := ringChar F
  have : CharP F p := ringChar.charP _
  have : NeZero p := ⟨CharP.char_ne_zero_of_finite F _⟩
  have : Fact p.Prime := CharP.char_is_prime_of_pos F p
  have : NeZero n := ⟨by omega⟩
  let E := FiniteField.Extension F p n
  have hr : finrank F E = n := FiniteField.finrank_extension F p n
  let b := finBasisOfFinrankEq F E hr
  obtain ⟨ℓ,hl⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero (α := E))
  let v := GI.Symplectic.matrixEquiv b hl
  obtain ⟨q,hq,hk⟩ := GI.LogSquared.Models.quotient ((QuotientGroup.congr _ _ v (map_center_eq v)).trans e)
  refine (Symp.outer_count hl q hq hk.le (by omega)).trans ?_
  exact (Nat.mul_le_mul_right _ (show 2 ≤ Nat.card F from Finite.one_lt_card)).trans
    (by rw [← pow_succ']; exact Nat.pow_le_pow_right Nat.card_pos (by decide))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

