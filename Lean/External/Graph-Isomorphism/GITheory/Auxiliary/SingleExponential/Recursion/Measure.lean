module

public import GITheory.Auxiliary.SingleExponential.Recursion.Budget
public import GITheory.Group.Height.Sections
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

/-!
# Sizes for actual subgroups and field extensions

The ambient permutation domain remains fixed during supplied cuts. The
integer dimensions are transported along the whole tower of finite fields.
-/

namespace GI.Auxiliary.SingleExponential.Recursion

open Equiv GI.Height Module

namespace Size

variable {G X : Type} [Group G] [Finite G] [Fintype X]
    (π : G →* Perm X) (hi : Function.Injective π)
    {C : ℕ} {K L : Subgroup G}

noncomputable def ofGroup (π : G →* Perm X) (hi : Function.Injective π)
    (K : Subgroup G) (M bank : ℕ) (hp : 0 < M) (hb : bank ≤ C * Fintype.card X) :
    Size C where
  s := Fintype.card X
  M := M
  mass := GI.Height.mass K
  forest := bank
  positive := hp
  height := by
    refine (mass.mono K).trans ?_
    rw [mass.subgroup π hi, ← Nat.card_eq_fintype_card]
    exact (mass.permutation _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  retained := hb

theorem mass_le (h : L ≤ K) : GI.Height.mass L ≤ GI.Height.mass K :=
  mass.injective (Subgroup.inclusion h) (Subgroup.inclusion_injective h)

theorem mass_lt (h : L < K) : GI.Height.mass L < GI.Height.mass K := by
  have hh := mass.strict (L.subgroupOf K) (mt Subgroup.subgroupOf_eq_top.mp h.not_ge)
  rwa [mass.congr (Subgroup.subgroupOfEquivOfLe h.le)] at hh

theorem orbit_loss {M m t : ℕ} (ht : 2 ≤ t) (hd : t * m ^ 2 ≤ M ^ 2) :
    t * m ^ 16 ≤ M ^ 16 := by
  have hh := Nat.pow_le_pow_left hd 8
  rw [mul_pow, ← pow_mul, ← pow_mul] at hh
  apply le_trans _ hh
  apply Nat.mul_le_mul_right
  simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < t by omega) (by decide : 1 ≤ 8)

theorem orbit_count {t c : ℕ} (ht : 2 ≤ t) (hc : 2 ≤ c) : t ^ 2 ≤ t ^ c :=
  Nat.pow_le_pow_right (by omega) hc

theorem side_degree {s t : ℕ} (ht : 3 * t ≤ 2 * s) : 4 * t ≤ 3 * s := by omega

end Size

namespace Field

variable {F K L V : Type*} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]
  [Algebra K L] [IsScalarTower F K L]

theorem tower (m : ℕ) :
    finrank F L * m = finrank F K * (finrank K L * m) := by
  rw [← finrank_mul_finrank F K L, mul_assoc]

theorem charge [AddCommGroup V] [Module F V] [Module K V] [IsScalarTower F K V] :
    finrank F K * finrank K V = finrank F V := finrank_mul_finrank _ _ _

theorem cost [AddCommGroup V] [Module F V] [Module K V]
    [IsScalarTower F K V] [Nontrivial V] [Module.Finite K V] :
    finrank F K ≤ finrank F V := by
  rw [← charge (K := K) (V := V)]
  exact Nat.le_mul_of_pos_right _ (show 0 < finrank K V from finrank_pos)

theorem smaller [Module.Finite F K] {m n : ℕ} (h : finrank K L * n < m) :
    finrank F L * n < finrank F K * m := by
  rw [tower (K := K)]
  exact Nat.mul_lt_mul_of_pos_left h finrank_pos

theorem same {m n b : ℕ} (h : b * (finrank K L * n) ^ 16 ≤ m ^ 16) :
    b * (finrank F L * n) ^ 16 ≤ (finrank F K * m) ^ 16 := by
  rw [tower (K := K), mul_pow, mul_pow (finrank F K), Nat.mul_left_comm b]
  exact Nat.mul_le_mul_left _ h

theorem fresh {m n k : ℕ} (h : finrank K L * n ≤ k * m) :
    finrank F L * n ≤ k * (finrank F K * m) := by
  rw [tower (K := K), Nat.mul_left_comm k]
  exact Nat.mul_le_mul_left _ h

end Field
end GI.Auxiliary.SingleExponential.Recursion
