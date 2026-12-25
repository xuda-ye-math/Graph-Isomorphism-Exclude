module

public import GITheory.LogSquared.Classical.PolarEraseIndex
public import GITheory.LogSquared.Classical.PolarKernel

@[expose] public section

/-!
# A uniform stopping bound for the projective orbit
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

open Module GI.Height.OuterBudget.Quad GI.Simple.OuterOrder
variable [Finite W] [Finite F]

attribute [local instance] finiteAut

theorem small_order {m : ℕ} (Q : QuadraticForm F W) (hm : finrank F W ≤ m) :
    Nat.card (group Q) ≤ Nat.card F ^ (m*m) := by
  let _ := Module.Finite.of_finite (R := F) (M := W)
  have ho := GI.Simple.linear_order (fun g : group Q => g.val.toLinearMap)
    (LinearEquiv.toLinearMap_injective.comp Subtype.val_injective)
    (MonoidHom.id (↥(group Q))) Function.surjective_id
  rw [natCard_eq_pow_finrank (K := F) (V := W),← pow_mul] at ho
  exact ho.trans (Nat.pow_le_pow_right Nat.card_pos (Nat.mul_le_mul hm hm))

theorem erased_full {N : Subgroup (omegaGroup Q)} (hq : Q.polarBilin.Nondegenerate)
    (hn : Erases N) : (N.map (into Q)).index ≤ Nat.card F ^ 36 := by
  generalize he : finrank F W = m
  induction m using Nat.strong_induction_on generalizing W with
  | ind m ih =>
    by_cases h : m ≤ 6
    · let U := N.map (into Q)
      have hc := Nat.le_mul_of_pos_right U.index (Nat.card_pos (α := U))
      rw [Subgroup.index_mul_card] at hc
      exact hc.trans (small_order Q (m := 6) (by omega))
    obtain ⟨P⟩ := plane (Levi.radical hq) (by omega)
    have hd := P.dimension
    exact (peel P hq (by omega) hn).trans
      (ih _ (by omega : finrank F P.rest < m) (Levi.tail_nondeg P hq) (tail_erases P hn) rfl)

theorem erased {N : Subgroup (omegaGroup Q)} (hq : Q.polarBilin.Nondegenerate)
    (hn : Erases N) : N.index ≤ Nat.card F ^ 36 := by
  have hc := Nat.card_le_card_of_injective (into Q) into_inj
  rw [← N.index_mul_card,← (N.map (into Q)).index_mul_card,
    Subgroup.card_map_of_injective into_inj] at hc
  exact (le_of_mul_le_mul_right hc Nat.card_pos).trans (erased_full hq hn)

variable {V : Type u} [AddCommGroup V] [Module F V] [Finite V] {R : QuadraticForm F V}
    (A : Frame Q R)

theorem erases_of_quiet (hq : Q.polarBilin.Nondegenerate) (hd : 7 ≤ finrank F W)
    (hr : R.polarBilin.Nondegenerate) (hv : 3 ≤ finrank F V) (hw : 9 ≤ finrank F W)
    {N : Subgroup (omegaGroup Q)} [N.Normal]
    (hn : ∀ v, A.Y hq hd v ∈ N) : Erases N := by
  obtain ⟨D⟩ := plane (Levi.radical hr) hv
  let B : Plane A.y.tail := ⟨⟨A.i D.u,A.py _⟩,⟨A.i D.v,A.py _⟩,
    (A.value _).trans D.left,(A.value _).trans D.right,by
      change polar Q (A.i D.u) (A.i D.v) = 1
      rw [polar,← map_add,A.value,A.value,A.value]
      exact D.dual⟩
  exact all_rows A.y hq hd N B (by have := A.y.dimension; omega) (hn D.u)

end GI.LogSquared.Classical.Polar
