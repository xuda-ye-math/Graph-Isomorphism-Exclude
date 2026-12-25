module

public import GITheory.LogSquared.Positions.Motion

@[expose] public section

/-!
# Counting bad tuples by the largest nonidentity fixed space
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}

open scoped GI.Linear
variable [Finite V]

theorem trial_power {b v a : ℕ} (hv : 0 < v) (h : b^4 ≤ v^3) (ha : a^4 < v^n) :
    a * b^n < v^n := by
  by_contra! hle
  apply (Nat.pow_le_pow_left hle 4).not_gt
  rw [mul_pow,pow_right_comm b n 4]
  calc
    _ ≤ a^4 * (v^3)^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ < v^n * (v^3)^n := Nat.mul_lt_mul_of_pos_right ha (by positivity)
    _ = _ := by rw [pow_right_comm v 3 n,← pow_succ']

theorem regular_tuple (h : ∀ g : J, g ≠ 1 → Nat.card (fixedSpace g)^4 ≤ Nat.card V^3)
    (ha : Nat.card J ^ 4 < Nat.card V ^ n) :
    ∃ x : Fin n → V, ∀ g : J, (∀ i, g.val (x i) = x i) → g = 1 := by
  classical
  by_contra! hf
  let B := {g : J // g ≠ 1}
  have hne : Nonempty B := by
    obtain ⟨g,_,hg⟩ := hf (fun _ => 0)
    exact ⟨g,hg⟩
  let _ := Fintype.ofFinite B
  let f : (Σ g : B, Fin n → fixedSpace g.val) → (Fin n → V) := fun z i => (z.2 i).val
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨g,hg,hg'⟩ := hf x
    exact ⟨⟨⟨g,hg'⟩,fun i => ⟨x i,(fixedSpace_iff g _).mpr (hg i)⟩⟩,rfl⟩
  obtain ⟨g,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun g : B => Nat.card (fixedSpace g.val)) Finset.univ_nonempty
  have ht := trial_power Nat.card_pos (h g.val g.property) ha
  apply ht.not_ge
  have hcard := Nat.card_le_card_of_surjective f hs
  rw [Nat.card_fun,Nat.card_fin,Nat.card_sigma] at hcard
  refine hcard.trans ?_
  have hb : Nat.card B ≤ Nat.card J := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  apply le_trans _ (Nat.mul_le_mul_right _ hb)
  rw [Nat.card_eq_fintype_card,← Finset.card_univ,← smul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro a hmem
  rw [Nat.card_fun,Nat.card_fin]
  exact Nat.pow_le_pow_left (hm a hmem) n

end Test

end GI.LogSquared.Positions
end

