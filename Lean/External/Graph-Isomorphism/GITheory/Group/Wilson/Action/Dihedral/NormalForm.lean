module

public import GITheory.Group.Wilson.Action.Dihedral.Coordinates
public import GITheory.Group.Wilson.Action.Torus.Weyl

@[expose] public section

/-!
# Dihedral normal form and the stabilizer of the positive roots

Moving a torus element left across a reflection keeps it in the
torus. The remaining word is a power of the turn or the first
reflection times such a power. Among these sixteen permutations
only the identity preserves the positive interval.
-/

namespace GI.Wilson

variable {F : Type*} [Field F] [CharP F 2] (τ : F ≃+* F)

theorem rhoN_turnN : rhoN τ * turnN τ = sigmaN τ := by
  rw [turnN,← mul_assoc,rhoN_sq,one_mul]

theorem turnN_add_one (k : Fin 8) :
    turnN τ ^ (k+1).val = turnN τ * turnN τ ^ k.val := by
  rw [← pow_succ']
  have h : (k+1).val = (k.val+1)%8 := rfl
  by_cases hk : k.val = 7
  · rw [h,hk]
    change turnN τ ^ 0 = turnN τ ^ 8
    rw [pow_zero,turnN_eight]
  rw [h,Nat.mod_eq_of_lt (by omega : k.val+1 < 8)]

theorem turnN_sub_one (k : Fin 8) :
    turnN τ ^ k.val = turnN τ * turnN τ ^ (k-1).val := by
  have h := turnN_add_one τ (k-1)
  rwa [show k-1+1 = k by fin_cases k <;> decide] at h

theorem N_normal_form {τ : F ≃+* F} (hτ : Twist τ) (n : N τ) :
    ∃ h : N τ, h.val ∈ H τ ∧ ∃ k : Fin 8,
      n = h * turnN τ ^ k.val ∨ n = h * (rhoN τ * turnN τ ^ k.val) := by
  refine N_induction_left τ (fun g => ∃ h : N τ, h.val ∈ H τ ∧ ∃ k : Fin 8,
    g = h * turnN τ ^ k.val ∨ g = h * (rhoN τ * turnN τ ^ k.val)) ?_ ?_ ?_ ?_ n
  · refine ⟨1,(H τ).one_mem,0,Or.inl ?_⟩
    rw [one_mul]
    exact (pow_zero _).symm
  · rintro a ha g ⟨h,hh,k,hg⟩
    refine ⟨a*h,(H τ).mul_mem ha hh,k,?_⟩
    rcases hg with rfl | rfl
    · exact Or.inl (mul_assoc _ _ _).symm
    · exact Or.inr (mul_assoc _ _ _).symm
  · rintro g ⟨h,hh,k,hg⟩
    refine ⟨rhoN τ * h * (rhoN τ)⁻¹,rho_H hτ h.val hh,k,?_⟩
    rcases hg with rfl | rfl
    · right
      simp only [mul_assoc,inv_mul_cancel_left]
    left
    simp only [rhoN_inv,mul_assoc]
  rintro g ⟨h,hh,k,hg⟩
  refine ⟨sigmaN τ * h * (sigmaN τ)⁻¹,sigma_H τ h.val hh,?_⟩
  rcases hg with rfl | rfl
  · refine ⟨k+1,Or.inr ?_⟩
    rw [turnN_add_one,← mul_assoc (rhoN τ) (turnN τ),rhoN_turnN]
    simp only [mul_assoc,inv_mul_cancel_left]
  refine ⟨k-1,Or.inl ?_⟩
  rw [turnN_sub_one τ k,← mul_assoc (rhoN τ) (turnN τ),rhoN_turnN,sigmaN_inv]
  simp only [mul_assoc]

theorem turnPerm_stabilizer : ∀ k : Fin 8,
    (∀ i : Fin 16, i.val < 8 → ((turnPerm ^ k.val) i).val < 8) → k = 0 := by
  decide

theorem rhoPerm_turnPerm_not : ∀ k : Fin 8,
    ¬ ∀ i : Fin 16, i.val < 8 → ((rhoPerm * turnPerm ^ k.val) i).val < 8 := by
  decide

theorem rootPerm_stabilizer {τ : F ≃+* F} (hτ : Twist τ) (n : N τ)
    (hn : ∀ i : Fin 16, i.val < 8 → (rootPerm τ n i).val < 8) : n.val ∈ H τ := by
  obtain ⟨h,hh,k,rfl | rfl⟩ := N_normal_form hτ n
  · rw [map_mul,rootPerm_H τ h hh,one_mul,map_pow,rootPerm_turnN] at hn
    have hk := turnPerm_stabilizer k hn
    rw [hk,Fin.val_zero,pow_zero,mul_one]
    exact hh
  rw [map_mul,rootPerm_H τ h hh,one_mul,map_mul,rootPerm_rhoN,map_pow,rootPerm_turnN] at hn
  exact (rhoPerm_turnPerm_not k hn).elim

theorem rootPerm_kernel {τ : F ≃+* F} (hτ : Twist τ) (n : N τ) :
    rootPerm τ n = 1 ↔ n.val ∈ H τ := by
  refine ⟨fun h => rootPerm_stabilizer hτ n ?_,rootPerm_H τ n⟩
  rw [h]
  exact fun _ hi => hi

end GI.Wilson
