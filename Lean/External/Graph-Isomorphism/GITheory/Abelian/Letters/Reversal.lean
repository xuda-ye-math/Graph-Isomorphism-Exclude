module

public import GITheory.Abelian.Letters.Lift

@[expose] public section

/-!
# Reversing commutator lifts of odd cycles
-/

namespace GI.Abelian.Letters

open scoped commutatorElement

namespace Lift

variable {H Q R : Type*} [Group H] [Group Q] [Ring R] (L : Lift H Q R)

theorem unit_pow_commutes {x : Q} {n : ℕ} (hx : x^n = 1) (y : Q) :
    Commute (L.unit x ^ n) (L.unit y) := by
  rw [unit,unit,← map_pow]
  exact L.central _ (by rw [map_pow,L.section_eq,hx]) _

theorem pair_reverse {y : Q} (hy : y^2 = 1) (x : Q) :
    L.pair x y * L.unit y = L.unit y * (L.pair x y)⁻¹ := by
  have he := (L.unit_pow_commutes hy x).eq
  calc
    _ = L.unit x * L.unit y * (L.unit x)⁻¹ := by rw [pair,commutatorElement_def]; group
    _ = L.unit x * L.unit y ^ 2 * (L.unit y)⁻¹ * (L.unit x)⁻¹ := by group
    _ = _ := by rw [← he,sq,pair,commutatorElement_inv,commutatorElement_def]; simp only [mul_assoc]

theorem pair_pow {x y : Q} {n : ℕ} (hx : x^n = 1) (he : MulAut.conj y x = x⁻¹) :
    L.pair x y ^ n = 1 := by
  let z := MulAut.conj (L.rep y) (L.rep x)
  have hz : L.q z = x⁻¹ := by
    rw [← he,MulAut.conj_apply]
    simp only [z,MulAut.conj_apply,map_mul,map_inv,L.section_eq]
  have hf : L.f z = MulAut.conj (L.unit y) (L.unit x) := by
    simp only [z,MulAut.conj_apply,map_mul,map_inv,unit]
  have hc : Commute (L.unit x) (L.f z) := by
    have h := (L.central (L.rep x * z) (by rw [map_mul,L.section_eq,hz,mul_inv_cancel])
      (L.rep x)).eq
    rw [map_mul,mul_assoc] at h
    exact (mul_left_cancel h).symm
  have hp : L.f z ^ n = L.unit x ^ n := by
    rw [hf,← map_pow,MulAut.conj_apply,← (L.unit_pow_commutes hx y).eq,mul_inv_cancel_right]
  have ht : L.pair x y = L.unit x * (L.f z)⁻¹ := by
    rw [hf,MulAut.conj_apply,pair,commutatorElement_def]
    group
  rw [ht,hc.inv_right.mul_pow,inv_pow,hp,mul_inv_cancel]

theorem pair_commute {z w x y : Q} (hx : Commute z x) (hy : Commute z y)
    (kx : Commute w x) (ky : Commute w y) : Commute (L.pair z w) (L.pair x y) := by
  have hz := L.commutes hx hy
  have hw := L.commutes kx ky
  rw [pair,commutatorElement_def]
  exact ((hz.mul_left hw).mul_left hz.inv_left).mul_left hw.inv_left

end Lift
end GI.Abelian.Letters
