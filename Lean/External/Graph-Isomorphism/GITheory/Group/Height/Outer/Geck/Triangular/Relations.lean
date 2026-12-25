module

public import GITheory.Group.Height.Outer.Geck.Triangular.Basic

@[expose] public section

/-!
# Integral generator relations after changing coefficients

These identities require no characteristic restriction on the target
field. In the mixed relation at distinct indices we separate the
integral commutation identity from its scalar extension.
-/

namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] (K : Type*) [Field K]

theorem lie_intMap {J : Type*} [Fintype J] (A B : Matrix J J ℤ) :
    ⁅A.map (Int.castRingHom K),B.map (Int.castRingHom K)⁆ =
      (Int.castRingHom K).mapMatrix ⁅A,B⁆ := by
  rw [Ring.lie_def,Ring.lie_def,map_sub,map_mul,map_mul]
  rfl

theorem lie_H_H (i j : b.support) : ⁅H K i,H K j⁆ = 0 := by
  rw [H,H,lie_intMap,GeckConstruction.lie_h_h,map_zero]

theorem lie_H_E (i j : b.support) : ⁅H K i,E K j⁆ = (b.cartanMatrix j i : K) • E K j := by
  rw [H,E,lie_intMap,GeckConstruction.lie_h_e,map_zsmul,Int.cast_smul_eq_zsmul]
  rfl

theorem lie_H_F (i j : b.support) : ⁅H K i,F K j⁆ = -(b.cartanMatrix j i : K) • F K j := by
  rw [H,F,lie_intMap,GeckConstruction.lie_h_f,map_zsmul,← Int.cast_neg,Int.cast_smul_eq_zsmul]
  rfl

theorem lie_E_F_same [P.IsReduced] (i : b.support) : ⁅E K i,F K i⁆ = H K i := by
  rw [E,F,lie_intMap,GeckConstruction.lie_e_f_same]
  rfl

theorem lie_E_F_of_zero {i j : b.support}
    (h : ⁅GeckConstruction.e i,GeckConstruction.f j⁆ = 0) : ⁅E K i,F K j⁆ = 0 := by
  rw [E,F,lie_intMap,h,map_zero]

end GI.Geck.Bruhat
