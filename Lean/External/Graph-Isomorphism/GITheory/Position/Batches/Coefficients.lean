module

public import GITheory.Algebra.Finite.Units

@[expose] public section

/-!
# The induced coefficient algebra of a cyclic span

The opposite endomorphism algebra uses row-vector multiplication.
For a right C-module and any subspace U, first restrict to coefficients
preserving U, then take their image in that algebra. Every unit of the
image lifts to a unit of C preserving U.
-/

namespace GI.Position.Batches

open Module MulOpposite GI.FiniteAlgebra

abbrev RowEnd (F V : Type*) [Field F] [AddCommGroup V] [Module F V] := (End F V)ᵐᵒᵖ

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem row_ext {a b : RowEnd F V} (h : ∀ x, a.unop x = b.unop x) : a = b :=
  unop_injective (LinearMap.ext h)

theorem row_mul (a b : RowEnd F V) (x : V) :
    (a*b).unop x = b.unop (a.unop x) := rfl

theorem row_one (x : V) : (1 : RowEnd F V).unop x = x := rfl

def rowUnit (e : V ≃ₗ[F] V) : (RowEnd F V)ˣ :=
  ⟨op e.toLinearMap, op e.symm.toLinearMap,
    row_ext e.symm_apply_apply, row_ext e.apply_symm_apply⟩

theorem rowUnit_apply (e : V ≃ₗ[F] V) (x : V) : (rowUnit e).val.unop x = e x := rfl

theorem rowUnit_inv (e : V ≃ₗ[F] V) : (rowUnit e)⁻¹ = rowUnit e.symm := rfl

variable (C : Type*) [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  (U : Submodule F V)

def preserving : Subalgebra F C where
  carrier := {c | ∀ x ∈ U, op c • x ∈ U}
  one_mem' x hx := by rw [op_one,one_smul]; exact hx
  mul_mem' {c d} hc hd x hx := by rw [op_mul,mul_smul]; exact hd _ (hc _ hx)
  zero_mem' x _ := by rw [op_zero,zero_smul]; exact U.zero_mem
  add_mem' {c d} hc hd x hx := by rw [op_add,add_smul]; exact U.add_mem (hc x hx) (hd x hx)
  algebraMap_mem' a x hx := by
    rw [Algebra.algebraMap_eq_smul_one,op_smul,op_one,smul_assoc,one_smul]
    exact U.smul_mem _ hx

def restrictHom : preserving C U →ₐ[F] RowEnd F U where
  toFun c := op ((Algebra.lsmul F F V (op c.val)).restrict
    (p := U) (q := U) c.property)
  map_one' := row_ext fun x => Subtype.ext (by
    change op (1 : C) • x.val = x.val
    rw [op_one,one_smul])
  map_mul' c d := row_ext fun x => Subtype.ext (by
    change op (c.val*d.val) • x.val = op d.val • op c.val • x.val
    rw [op_mul, mul_smul])
  map_zero' := row_ext fun x => Subtype.ext (by
    change op (0 : C) • x.val = 0
    rw [op_zero, zero_smul])
  map_add' c d := row_ext fun x => Subtype.ext (by
    change op (c.val+d.val) • x.val = op c.val • x.val + op d.val • x.val
    rw [op_add,add_smul])
  commutes' a := row_ext fun x => Subtype.ext (by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change op (a • (1 : C)) • x.val = a • x.val
    rw [op_smul, op_one, smul_assoc, one_smul])

def induced : Subalgebra F (RowEnd F U) := (restrictHom C U).range

theorem induced_iff (z : RowEnd F U) :
    z ∈ induced C U ↔ ∃ c : C, ∀ x : U, (z.unop x).val = op c • x.val := by
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨c.val,fun _ => rfl⟩
  · rintro ⟨c,h⟩
    have hc : c ∈ preserving C U := by
      intro x hx
      rw [← show (z.unop ⟨x,hx⟩).val = op c • x from h ⟨x,hx⟩]
      exact (z.unop _).property
    exact ⟨⟨c,hc⟩,row_ext fun x => Subtype.ext (h x).symm⟩

theorem induced_unit [Module.Finite F C] (u : (induced C U)ˣ) :
    ∃ c : Cˣ, ∀ x : U, (u.val.val.unop x).val = op c.val • x.val := by
  let π : preserving C U →ₐ[F] induced C U := (restrictHom C U).rangeRestrict
  obtain ⟨v,hv⟩ := units_surjective F (A := ↥(preserving C U))
    (B := ↥(induced C U)) π.toRingHom (restrictHom C U).rangeRestrict_surjective u
  refine ⟨Units.map (preserving C U).val.toMonoidHom v,fun x => ?_⟩
  change π v.val = u.val at hv
  rw [← hv]
  rfl

end GI.Position.Batches
