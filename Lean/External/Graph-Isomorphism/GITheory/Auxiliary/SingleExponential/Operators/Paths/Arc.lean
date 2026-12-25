module

public import GITheory.Auxiliary.SingleExponential.Operators.Motion

@[expose] public section

/-!
# Affine transport of endpoint corrections

An oriented walk acts on native corner units by its algebra
identification followed by multiplication by a fixed unit. The
weights are functions of labels, so no lift words are stored.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Paths

variable {F G A B C D : Type} [Field F]
    [Ring A] [Algebra F A] [Ring B] [Algebra F B] [Ring C] [Algebra F C]
    [Ring D] [Algebra F D]

/-- The flag selects the destination system. With `false` both
ends use the source. With `true` the final transfer is appended. -/
structure Arc (F G A B : Type) [Field F] [Ring A] [Algebra F A] [Ring B] [Algebra F B] where
  map : A ≃ₐ[F] B
  cost : Bool → G → Bˣ

namespace Arc

variable (u : Arc F G A B) (v : Arc F G B C) (w : Arc F G C D)

abbrev unitMap {A B : Type} [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (e : A ≃ₐ[F] B) := Units.map e.toMonoidHom

def out (t : Bool) (g : G) (a : Aˣ) : Bˣ := unitMap u.map a * u.cost t g

def refl (F G A : Type) [Field F] [Ring A] [Algebra F A] : Arc F G A A :=
  ⟨AlgEquiv.refl,fun _ _ => 1⟩

def trans : Arc F G A C :=
  ⟨u.map.trans v.map,fun t g => unitMap v.map (u.cost t g) * v.cost t g⟩

def symm : Arc F G B A :=
  ⟨u.map.symm,fun t g => unitMap u.map.symm (u.cost t g)⁻¹⟩

theorem unitMap_inv (e : A ≃ₐ[F] B) (a : Aˣ) : unitMap e.symm (unitMap e a) = a :=
  Units.ext (e.symm_apply_apply a.val)

theorem unitMap_apply (e : A ≃ₐ[F] B) (a : Aˣ) :
    (unitMap e a).val = e a.val := rfl

theorem out_one (t : Bool) (g : G) : u.out t g 1 = u.cost t g := by rw [out,map_one,one_mul]

@[simp] theorem refl_out (t : Bool) (g : G) (a : Aˣ) : (refl F G A).out t g a = a :=
  (mul_one _).trans (Units.ext rfl)

@[simp] theorem trans_out (t : Bool) (g : G) (a : Aˣ) :
    (u.trans v).out t g a = v.out t g (u.out t g a) := by
  rw [out,out,out,map_mul,mul_assoc]
  rfl

@[simp] theorem symm_out (t : Bool) (g : G) (a : Aˣ) :
    u.symm.out t g (u.out t g a) = a := by
  change unitMap u.map.symm (unitMap u.map a * u.cost t g) *
    unitMap u.map.symm (u.cost t g)⁻¹ = a
  rw [← map_mul,mul_inv_cancel_right,unitMap_inv]

@[simp] theorem out_symm (t : Bool) (g : G) (a : Bˣ) :
    u.out t g (u.symm.out t g a) = a := by
  change unitMap u.map (unitMap u.map.symm a * unitMap u.map.symm (u.cost t g)⁻¹) *
    u.cost t g = a
  rw [← map_mul,show unitMap u.map (unitMap u.map.symm (a * (u.cost t g)⁻¹)) =
    a * (u.cost t g)⁻¹ from Units.ext (u.map.apply_symm_apply _),inv_mul_cancel_right]

theorem out_bijective (t : Bool) (g : G) : Function.Bijective (u.out t g) :=
  ⟨Function.LeftInverse.injective (u.symm_out t g),
    Function.RightInverse.surjective (u.out_symm t g)⟩

@[ext] theorem ext {u v : Arc F G A B} (h : u.map = v.map)
    (e : ∀ t g, u.out t g 1 = v.out t g 1) : u = v := by
  have : u.cost = v.cost := funext fun t => funext fun g =>
    (u.out_one t g).symm.trans ((e t g).trans (v.out_one t g))
  cases u
  cases v
  congr

@[simp] theorem trans_refl : u.trans (refl F G B) = u := by
  ext1
  · rfl
  simp

@[simp] theorem refl_trans : (refl F G A).trans u = u := by
  ext1
  · rfl
  simp

@[simp] theorem trans_symm : u.trans u.symm = refl F G A := by
  ext1
  · ext a
    exact u.map.symm_apply_apply a
  simp

@[simp] theorem symm_trans : u.symm.trans u = refl F G B := by
  ext1
  · ext a
    exact u.map.apply_symm_apply a
  simp

@[simp] theorem symm_symm : u.symm.symm = u := by
  ext1
  · rfl
  rename_i t g
  apply (u.symm.out_bijective t g).injective
  simp

theorem trans_assoc : (u.trans v).trans w = u.trans (v.trans w) := by
  ext1
  · rfl
  simp

end Arc

end GI.Auxiliary.SingleExponential.Operators.Paths
