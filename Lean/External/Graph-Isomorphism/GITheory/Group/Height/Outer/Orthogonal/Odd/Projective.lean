module

public import GITheory.Group.Height.Outer.Orthogonal.Odd.Equivalence
public import GITheory.Group.Height.Outer.Orthogonal.Odd.Perfect
public import GITheory.Group.Orthogonal.Projective
public import GITheory.Group.Symplectic.Projective

@[expose] public section

/-!
# Passing from the full orthogonal group to the projective derived group

For odd dimension in characteristic two the full group has the standard
symplectic matrix model. Away from the binary parameters of dimensions
three and five this group is perfect. In the two exceptional parameters
the linear action gives a direct order bound for the projective derived
group, without assuming that the full group equals its derived subgroup.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Symplectic GI.Orthogonal Module Matrix

universe u v

variable {F V : Type v} {T : Type u} [Field F] [Finite F] [AddCommGroup V]
  [Module F V] [Finite V] [Group T] {Q : QuadraticForm F V}

namespace OddSpace

theorem matrix_model {n : ℕ} (hQ : Q.radical = ⊥) (hc : (2 : F) = 0)
    (hd : finrank F V = 2 * (n + 1) + 1) :
    Nonempty (symplecticGroup (Fin (n+1)) F ≃* group Q) ∧
      ((2 < Nat.card F ∨ 5 < finrank F V) → Group.IsPerfect (group Q)) := by
  let p := ringChar F
  let : CharP F p := ringChar.charP _
  let : NeZero p := ⟨CharP.char_ne_zero_of_finite F _⟩
  let : Fact p.Prime := CharP.char_is_prime_of_pos F p
  let E := FiniteField.Extension F p (n+1)
  have hr : finrank F E = n + 1 := FiniteField.finrank_extension F p (n+1)
  let b := finBasisOfFinrankEq F E hr
  obtain ⟨ℓ,hℓ⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero (α := E))
  obtain ⟨w⟩ := equivalence hQ hc hℓ (by rw [hr,hd])
  refine ⟨⟨(matrixEquiv b hℓ).symm.trans w⟩,fun hs => ?_⟩
  have h : 2 < Nat.card F ∨ 4 < Nat.card E := by
    rcases hs with h|h
    · exact Or.inl h
    right
    rw [natCard_eq_pow_finrank (K := F) (V := E),hr]
    have hf : 1 < Nat.card F := Finite.one_lt_card
    exact lt_of_lt_of_le (by decide : 4 < (2:ℕ)^3)
      ((Nat.pow_le_pow_left hf 3).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have : Group.IsPerfect (Sp ℓ) := perfect hc hℓ h
  exact Group.IsPerfect.ofSurjective (f := w.toMonoidHom) w.surjective

omit [Finite F] in
theorem small_order (hf : Nat.card F = 2) (hd : finrank F V ≤ 5)
    (e : (omegaGroup Q ⧸ Subgroup.center (omegaGroup Q)) ≃* T) :
    Nat.card T ≤ 2^25 := by
  let _ : Finite (omegaGroup Q) := Finite.of_injective (fun g : omegaGroup Q => g.val.toFun)
    (fun _ _ he => Subtype.ext (LinearEquiv.ext (congrFun he)))
  let _ := Module.Finite.of_finite (R := F) (M := V)
  let q := QuotientGroup.mk' (Subgroup.center (omegaGroup Q))
  have ho := Simple.linear_order (fun g : omegaGroup Q => g.val.toLinearMap)
    (LinearEquiv.toLinearMap_injective.comp Subtype.val_injective)
    (e.toMonoidHom.comp q) (e.surjective.comp (QuotientGroup.mk'_surjective _))
  rw [natCard_eq_pow_finrank (K := F) (V := V),hf,← pow_mul] at ho
  exact ho.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hd hd))

end OddSpace

theorem odd_characteristic_two (Q : QuadraticForm F V) (hQ : Q.radical = ⊥)
    (hn : 3 ≤ finrank F V) (hc : (2 : F) = 0) (ho : Odd (finrank F V))
    (e : (omegaGroup Q ⧸ Subgroup.center (omegaGroup Q)) ≃* T) :
    (Nat.card F = 2 ∧ finrank F V ≤ 5 ∧ Nat.card T ≤ 2^25) ∨
      Simple.ProjectiveSymplectic.{u,v} T := by
  by_cases hs : 2 < Nat.card F ∨ 5 < finrank F V
  · right
    obtain ⟨k,hk⟩ := ho
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    obtain ⟨⟨w⟩,hw⟩ := OddSpace.matrix_model hQ hc hk
    have : Group.IsPerfect (group Q) := hw hs
    have he : omegaGroup Q = group Q := Subgroup.commutator_eq_self
    let a := w.trans (MulEquiv.subgroupCongr he.symm)
    exact ⟨n,F,inferInstance,inferInstance,
      ⟨(QuotientGroup.congr _ _ a (Subgroup.map_center_eq a)).trans e⟩⟩
  have hf : Nat.card F = 2 := by have : 1 < Nat.card F := Finite.one_lt_card; omega
  exact Or.inl ⟨hf,by omega,OddSpace.small_order hf (by omega) e⟩

set_option exponentiation.threshold 1024 in
theorem polar_singular (Q : QuadraticForm F V) (hQ : Q.radical = ⊥)
    (hn : 3 ≤ finrank F V) (hd : ¬ Q.polarBilin.Nondegenerate)
    (e : (omegaGroup Q ⧸ Subgroup.center (omegaGroup Q)) ≃* T) :
    Nat.card T ≤ 2^1024 ∨ Simple.ProjectiveSymplectic.{u,v} T := by
  obtain ⟨hc,ho⟩ := OddSpace.singular hQ hd
  refine (odd_characteristic_two Q hQ hn hc ho e).imp_left fun h => ?_
  exact h.2.2.trans (Nat.pow_le_pow_right (by decide) (by decide))

end GI.Height.OuterBudget.Quad
