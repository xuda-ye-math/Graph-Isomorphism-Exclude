module

public import GITheory.Auxiliary.SingleExponential.Linearization.LabelsOver

@[expose] public section

/-!
# Forcing the two matrices to agree

Both distinguished vectors act identically on the embedded
residue ring. At a fixed label the quotient of any two allowed
matrices is a coefficient matrix. Evaluation at one detects whether
this quotient is the identity.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Auxiliary.SingleExponential.Linearization

open Module MulOpposite GI.Auxiliary.Radical GI.Auxiliary.Residue

variable {F W U : Type*} [Field F] [Ring W] [Algebra F W] [AddCommGroup U] [Module F U]
    {C : Subalgebra F W}

namespace Augmented

variable (A : Augmented C U)

open GI.Position.Batches GI.Auxiliary.SingleExponential.Components

def fixes (v : A.ambient) : Prop := ∀ z : W, v.unop (A.copy z) = A.copy z

theorem fixed_shift {v : A.ambient} (h : A.fixes v) (p : A.ambientˣ)
    (hp : p.val ∈ A.coeff.range) : A.fixes (p.val * v * (p⁻¹).val) := by
  obtain ⟨c,hc⟩ := hp
  change A.coeff c = p.val at hc
  intro z
  rw [row_mul,row_mul,← hc,coeff_copy,h,← coeff_copy,hc,← row_mul,Units.mul_inv,row_one]

namespace Action

variable {A} {H G : Type*} [Group H] [Group G] {T : A.Action H}

namespace Over

variable (D : T.Over G)

variable [Finite A.ambient]

theorem on_ring {a : G} {p : A.ambientˣ} (hp : D.family.allows a p) (z : W) :
    p.val.unop (A.copy z) = A.copy (z * A.read p.val) := by
  obtain ⟨g,_,rfl⟩ := D.realizes hp
  rw [T.read]
  exact T.transform_copy g z

theorem common {x y : A.ambient} (hx : A.fixes x) (hy : A.fixes y)
    {a : G} {p r : A.ambientˣ} (h : Pass D.family D.family x y a p r) : p = r := by
  have e : p.val.unop (A.copy 1) = r.val.unop (A.copy 1) := by
    have eq := LinearMap.congr_fun (congrArg unop h.eq) (A.copy 1)
    rw [row_mul,row_mul,hx,D.on_ring h.left,hy] at eq
    exact eq.trans (D.on_ring h.left 1).symm
  have q := (D.family.quotient h.right h.left).1
  have one : (p*r⁻¹).val = 1 := by
    apply A.read_injective q A.coeff.range.one_mem
    change (((p*r⁻¹).val).unop (A.copy 1)).val A.point = _
    rw [Units.val_mul,row_mul,e,← row_mul,Units.mul_inv]
    rfl
  exact mul_inv_eq_one.mp (Units.ext one)

theorem exact [IsSemisimpleRing C] {x y : U} (hx : A.proj x = 1) (hy : A.proj y = 1) (a : G) :
    a ∈ solutions D.family D.family (A.embed x) (A.embed y) ↔
      ∃ g : H, D.label g = a ∧ T.move g x = y := by
  constructor
  · rintro ⟨p,r,h⟩
    obtain rfl := D.common (A.on_copy hx) (A.on_copy hy) h
    obtain ⟨g,e,rfl⟩ := D.realizes h.right
    have eq := h.eq
    rw [T.transport] at eq
    exact ⟨g,e,A.injective ((T.matrix g).mul_right_inj.mp eq)⟩
  · rintro ⟨g,rfl,rfl⟩
    exact ⟨_,_,D.permits g,D.permits g,T.transport g x⟩

end Over
end Action

end Augmented
end GI.Auxiliary.SingleExponential.Linearization
