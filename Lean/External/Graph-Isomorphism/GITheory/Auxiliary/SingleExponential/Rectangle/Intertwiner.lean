module

public import GITheory.Auxiliary.SingleExponential.Rectangle.Inner

@[expose] public section

/-!
# A nonzero solution of the centralizing equations is a unit

The ambient operators in the linear system form a translate of the
coefficient algebra. Dividing by one centralizing lift puts any other
solution in the center. Simplicity makes that center a field.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Rectangle

open GI.FiniteAlgebra GI.Position GI.Position.Batches
open GI.Auxiliary.Projection GI.Auxiliary.Residue Module MulOpposite

variable {F G M : Type*} [Field F] [Group G] [Ring M] [Algebra F M]
    (E : Family F G M) (g : G)

def Intertwines (z : M) :=
  z*((E.lift g)⁻¹).val ∈ E.coeff ∧ ∀ a ∈ E.coeff, Commute z a

variable [Finite M] [IsSimpleRing E.coeff] [Group.IsPerfect G]

theorem nonzero : ∃ z : M, Intertwines E g z ∧ z ≠ 0 := by
  obtain ⟨p,hp,hc⟩ := central E g
  refine ⟨p.val,⟨hp,hc⟩,?_⟩
  intro h
  apply (one_ne_zero : (1 : E.coeff) ≠ 0)
  exact Subtype.ext (show (1 : M) = 0 by rw [← p.val_inv,h,zero_mul])

omit [Finite M] [Group.IsPerfect G] in
theorem central_unit (z : M) (hz : z ∈ E.coeff) (hc : ∀ a ∈ E.coeff, Commute z a)
    (hn : z ≠ 0) : IsUnit z := by
  classical
  let : Field (Subring.center E.coeff) := (IsSimpleRing.isField_center E.coeff).toField
  let a : E.coeff := ⟨z,hz⟩
  let b : Subring.center E.coeff := ⟨a,Subring.mem_center_iff.mpr fun t =>
    Subtype.ext (hc t.val t.property).symm.eq⟩
  have hb : b ≠ 0 := fun h => hn (congrArg (fun u : Subring.center E.coeff => u.val.val) h)
  exact ((isUnit_iff_ne_zero.mpr hb).map (Subring.center E.coeff).subtype).map E.coeff.val

theorem invertible (z : M) (hz : Intertwines E g z) (hn : z ≠ 0) : IsUnit z := by
  obtain ⟨p,hp,hc⟩ := central E g
  have h : z*(p⁻¹).val ∈ E.coeff := by
    have m := E.coeff.mul_mem hz.1 (E.quotient (E.base g) hp).1
    simpa only [Units.val_mul,mul_assoc,Units.inv_mul_cancel_left] using m
  have comm (a : M) (ha : a ∈ E.coeff) : Commute (z*(p⁻¹).val) a :=
    (hz.2 a ha).mul_left (hc a ha).units_inv_left
  have hne : z*(p⁻¹).val ≠ 0 := fun e => hn ((p⁻¹).mul_left_inj.mp (e.trans (zero_mul _).symm))
  have u := (central_unit E _ h comm hne).mul p.isUnit
  rwa [mul_assoc,Units.inv_mul,mul_one] at u

structure Adjusted where
  matrix : Mˣ
  valid : E.allows g matrix
  central : ∀ a ∈ E.coeff, Commute matrix.val a

def adjust (z : M) (hz : Intertwines E g z) (hn : z ≠ 0) : Adjusted E g :=
  ⟨(invertible E g z hz hn).unit,hz.1,hz.2⟩

end GI.Auxiliary.SingleExponential.Rectangle
