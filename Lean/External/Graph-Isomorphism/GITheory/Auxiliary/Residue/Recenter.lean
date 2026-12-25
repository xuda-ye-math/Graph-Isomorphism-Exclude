module

public import GITheory.Auxiliary.Residue.Products

@[expose] public section

/-!
# Recentring after a universal congruence

Right translation of the two lifts is reversible at the same labels.
The reduction works at any quotient, including the identity map.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

variable {G H : Type*} [Group G] [Group H]

open Commutant

namespace Family

variable (E : Family F G M)
variable (B : Family F H M) (u : Mˣ)

variable {W : Type*} [Ring W] [Algebra F W] (π : M →ₐ[F] W)

structure Origin where
  left : Mˣ
  right : Mˣ
  first : E.allows 1 left
  second : B.allows 1 right
  eq : π left.val = π (right*u).val

namespace Origin

variable {E B u π} (z : E.Origin B u π)

def target := z.right * u * z.left⁻¹

theorem normalized : π z.target.val = 1 := by
  rw [target,Units.val_mul,map_mul,← z.eq,← map_mul,Units.mul_inv,map_one]

theorem restore (x : Mˣ) : (x*z.left)*u⁻¹ = x*z.target⁻¹*z.right := by
  simp only [target,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]

variable [Finite M]

theorem exact_iff (g : G × H) : E.equation B z.target g ↔ E.equation B u g := by
  constructor
  · rintro ⟨x,hx,hy⟩
    refine ⟨x*z.left,(E.right z.first).mpr hx,?_⟩
    rw [z.restore]
    exact (B.right z.second).mpr hy
  · rintro ⟨x,hx,hy⟩
    have ht : E.allows g.1 (x*z.left⁻¹*z.left) := by rwa [inv_mul_cancel_right]
    have he := z.restore (x*z.left⁻¹)
    rw [inv_mul_cancel_right] at he
    exact ⟨x*z.left⁻¹,(E.right z.first).mp ht,(B.right z.second).mp (he ▸ hy)⟩

theorem all_iff {N : Type*} [Ring N] [Algebra F N] [Finite N]
    (ρ : M →ₐ[F] N) (g : G × H) :
    E.congruent B ρ z.target g ↔ E.congruent B ρ u g := by
  rw [E.image B ρ,E.image B ρ]
  let j := Units.map ρ.toMonoidHom
  have hl := E.preserves ρ z.first
  have hr := B.preserves ρ z.second
  have he : ∀ x : Nˣ, (x*j z.left)*(j u)⁻¹ = x*(j z.target)⁻¹*j z.right := by
    intro x
    simp only [target,map_mul,map_inv,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]
  constructor
  · rintro ⟨x,hx,hy⟩
    refine ⟨x*j z.left,((E.map ρ).right hl).mpr hx,?_⟩
    rw [he]
    exact ((B.map ρ).right hr).mpr hy
  · rintro ⟨x,hx,hy⟩
    have ht : (E.map ρ).allows g.1 (x*(j z.left)⁻¹*j z.left) := by rwa [inv_mul_cancel_right]
    have hh := he (x*(j z.left)⁻¹)
    rw [inv_mul_cancel_right] at hh
    exact ⟨x*(j z.left)⁻¹,((E.map ρ).right hl).mp ht,((B.map ρ).right hr).mp (hh ▸ hy)⟩

end Origin

end Family

end GI.Auxiliary.Residue
