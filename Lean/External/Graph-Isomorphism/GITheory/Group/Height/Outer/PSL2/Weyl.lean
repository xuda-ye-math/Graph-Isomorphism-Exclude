module

public import GITheory.Group.Height.Outer.PSL2.Root

@[expose] public section

/-!
# Reading a scalar from conjugation by opposite transvections

A conjugation identity between two unipotents lifts from the central
quotient since the center and the two unipotents have coprime orders.
Three entries of the lifted equation then determine the square scalar.
-/

namespace GI.Height.OuterBudget.RankTwo

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

variable {F : Type*} [Field F]

theorem weylIndices : (0 : Fin 2) ≠ 1 := by decide
local notation "u" => SpecialLinearGroup.transvection weylIndices (F := F)
local notation "l" => SpecialLinearGroup.transvection weylIndices.symm (F := F)
local notation "π" => LinearRoot.proj (Fin 2) F

theorem weyl {x : F} (hx : x ≠ 0) (y : F) :
    upper x * lower (-x⁻¹) * upper x * lower y =
      upper (-(x^2*y)) * (upper x * lower (-x⁻¹) * upper x) := by
  unfold upper lower
  simp only [← map_mul]
  apply congrArg
  apply SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_mul,Matrix.mul_apply,Fin.sum_univ_two,transvection_coe,single_apply] <;>
    field_simp <;> simp

variable [Finite F]

omit [Finite F] in
private theorem lift_eq [Fintype F] {a b : SL(2,F)}
    (ha : a ^ Fintype.card F = 1) (hb : b ^ Fintype.card F = 1)
    (h : π a = π b) : a = b := by
  let z := a⁻¹ * b
  have hz : z ∈ Subgroup.center SL(2,F) := QuotientGroup.eq.mp h
  have hc : Commute a z := Subgroup.mem_center_iff.mp hz _
  have he : a * z = b := mul_inv_cancel_left _ _
  rw [← he,hc.mul_pow,ha,one_mul,LinearRoot.central_power _ hz] at hb
  rwa [hb,mul_one] at he

theorem lift_shift (g : SL(2,F)) (c d : F)
    (h : π g * lower c = upper d * π g) : g * l c = u d * g := by
  let := Fintype.ofFinite F
  let q := Fintype.card F
  have hp (i j : Fin 2) (hij : i ≠ j) (x : F) :
      SpecialLinearGroup.transvection hij x ^ q = 1 := by
    rw [LinearRoot.root_pow,nsmul_eq_mul,show q = Fintype.card F from rfl,
      Nat.cast_card_eq_zero,zero_mul,transvection_coeff_zero]
  have hc : MulAut.conj g (l c) ^ q = 1 := by rw [← map_pow,hp,map_one]
  apply mul_inv_eq_iff_eq_mul.mp
  apply lift_eq hc (hp _ _ _ d)
  rw [MulAut.conj_apply,map_mul,map_mul,map_inv]
  exact mul_inv_eq_iff_eq_mul.mpr h

theorem read_shift (a b c d : F)
    (h : upper a * lower b * upper a * lower c =
      upper d * (upper a * lower b * upper a)) :
    d = -(a^2*c) := by
  let g := u a * l b * u a
  have hh : π g * lower c = upper d * π g := by
    simpa only [g,upper,lower,map_mul] using h
  have he := lift_shift g c d hh
  have h00 := congrArg (fun m : SL(2,F) => m.val 0 0) he
  have h01 := congrArg (fun m : SL(2,F) => m.val 0 1) he
  have h10 := congrArg (fun m : SL(2,F) => m.val 1 0) he
  simp [g,coe_mul,Matrix.mul_apply,Fin.sum_univ_two,transvection_coe,single_apply]
    at h00 h01 h10
  linear_combination a*h00 + (mul_eq_zero.mpr h01) - a^2*(mul_eq_zero.mpr h10)

end GI.Height.OuterBudget.RankTwo
