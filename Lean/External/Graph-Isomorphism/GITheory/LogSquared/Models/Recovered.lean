module

public import GITheory.LogSquared.Models.Select
public import GITheory.Group.Height.Outer.Orthogonal.Levi.Irreducible

@[expose] public section

/-!
# Both numerical bounds for every accepted isometry model
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open _root_.CFSG.Open GI.Simple.ClassicalBridge

variable [Finite T] [Nontrivial T] [Finite F] {n p r : ℕ}

theorem recovered_sp (hn : 20 ≤ 2*n) (e : Central (StatedSp n F) ≃* T) :
    Sizes T F (2*n) := by
  obtain ⟨w,_⟩ := sp_equiv n F
  obtain ⟨f⟩ := change_cover e w.symm
  obtain ⟨π,_,hk⟩ := quotient f
  exact from_linear hn le_rfl (π.comp diagonalSp) (pull_center π hk.le _ diagonal_injective)

theorem recovered_su (hn : 20 ≤ n) (hp : p.Prime) (hr : 1 ≤ r)
    (hf : Nat.card F = (p^r)^2) (e : Central (StatedSU n (p^r) F) ≃* T) :
    Sizes T F n := by
  let _ := Fintype.ofFinite F
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := charP_of_card_eq_prime_pow
    (show Fintype.card F = p^(r*2) by rw [← Nat.card_eq_fintype_card,hf,pow_mul])
  let _ : StarRing F :=
    { star := iterateFrobenius F p r
      star_involutive := by
        intro x
        change (x ^ (p ^ r)) ^ (p ^ r) = x
        rw [← pow_mul,← pow_two,← hf,Nat.card_eq_fintype_card,FiniteField.pow_card]
      star_mul := fun x y => (map_mul (iterateFrobenius F p r) x y).trans (mul_comm _ _)
      star_add := map_add (iterateFrobenius F p r) }
  obtain ⟨z,hz⟩ := power_moved (hp.two_le.trans (Nat.le_self_pow (by omega) _)) hf
  obtain ⟨w,_⟩ := su_equiv n (show ∀ x : F, star x = x^(p^r) from fun _ => rfl)
  obtain ⟨f⟩ := change_cover e w.symm
  obtain ⟨π,_,hk⟩ := quotient f
  have hs := unitary_sizes (show star z ≠ z from hz) (by rwa [Nat.card_fin]) π hk.le
  rwa [Nat.card_fin] at hs

theorem recovered_omega (hn : 20 ≤ n) (A : Matrix (Fin n) (Fin n) F)
    (hr : (quadratic A).polarBilin.Nondegenerate)
    (e : Central (matrixOmega (value A)) ≃* T) : Sizes T F n := by
  let w := (columns.symm.subgroupMap _).trans (MulEquiv.subgroupCongr (omega_map (quadratic A)))
  obtain ⟨f⟩ := change_cover e ((MulEquiv.subgroupCongr (omega_value A)).trans w.symm)
  obtain ⟨π,hπ,hk⟩ := quotient f
  have hd : Module.finrank F (Fin n → F) = n := by rw [Module.finrank_pi,Fintype.card_fin]
  have hs := orthogonal_sizes (Height.OuterBudget.Quad.Levi.radical hr) (by rwa [hd]) π hπ hk.le
  rwa [hd] at hs

end GI.LogSquared.Models

