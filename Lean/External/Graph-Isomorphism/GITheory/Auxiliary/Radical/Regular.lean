module

public import GITheory.Auxiliary.Radical.Stable

@[expose] public section

/-!
# The matched ring acts on the translation quotient
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

namespace Layer

variable (L : Layer F M)

theorem onLeft_add (r t : L.matched) : L.onLeft (r+t) = L.onLeft r + L.onLeft t := by
  apply L.by_rep
  intro x
  rw [LinearMap.add_apply,onLeft_cls,onLeft_cls,onLeft_cls,← map_add]
  exact congrArg L.cls (Subtype.ext (add_mul r.val.1 t.val.1 x.val))

theorem onRight_add (r t : L.matched) : L.onRight (r+t) = L.onRight r + L.onRight t := by
  apply L.by_rep
  intro x
  rw [LinearMap.add_apply,onRight_cls,onRight_cls,onRight_cls,← map_add]
  exact congrArg L.cls (Subtype.ext (mul_add x.val r.val.2 t.val.2))

theorem onLeft_mul (r t : L.matched) : L.onLeft (r*t) = L.onLeft r * L.onLeft t := by
  apply L.by_rep
  intro x
  rw [mul_apply_eq_comp,onLeft_cls,onLeft_cls,onLeft_cls]
  exact congrArg L.cls (Subtype.ext (mul_assoc r.val.1 t.val.1 x.val))

theorem onRight_mul (r t : L.matched) : L.onRight (r*t) = L.onRight t * L.onRight r := by
  apply L.by_rep
  intro x
  rw [mul_apply_eq_comp,onRight_cls,onRight_cls,onRight_cls]
  exact congrArg L.cls (Subtype.ext (mul_assoc x.val r.val.2 t.val.2).symm)

theorem scalar_left (c : F) : L.onLeft (algebraMap F L.matched c) = c • (1 : End F L.V) := by
  apply L.by_rep
  intro x
  rw [onLeft_cls,LinearMap.smul_apply,one_apply_eq_self,← map_smul]
  exact congrArg L.cls (Subtype.ext (Algebra.smul_def c x.val).symm)

theorem scalar_right (c : F) : L.onRight (algebraMap F L.matched c) = c • (1 : End F L.V) := by
  apply L.by_rep
  intro x
  rw [onRight_cls,LinearMap.smul_apply,one_apply_eq_self,← map_smul]
  exact congrArg L.cls (Subtype.ext ((Algebra.commutes c x.val).symm.trans (Algebra.smul_def c x.val).symm))

theorem mixed (r t : L.matched) (x : L.V) :
    L.onLeft r (L.onRight t x) = L.onRight t (L.onLeft r x) := by
  obtain ⟨v,rfl⟩ := L.repr x
  rw [onLeft_cls,onRight_cls,onRight_cls,onLeft_cls]
  exact congrArg L.cls (Subtype.ext (mul_assoc r.val.1 v.val t.val.2).symm)

theorem derivation (r t : L.matched) :
    L.delta (r*t) = L.onLeft r (L.delta t) + L.onRight t (L.delta r) := by
  simp only [delta,LinearMap.comp_apply,diff_mul,map_add,onLeft_cls,onRight_cls]

end Layer

end GI.Auxiliary.Radical
