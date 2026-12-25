module

public import GIReduce.LogSquared.Coordinates.SliceLoop

@[expose] public section

/-! # A rank-one projection encodes vectors as a left ideal -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open Module GI.FiniteAlgebra
namespace Corners
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]


namespace Slice
variable (s : Slice E V)

structure Column where
  v : s.U
  ne : v ≠ 0
  rank : finrank E s.U = 1

namespace Column
variable {s} (t : s.Column)

def value : V := t.v.val

theorem nonzero : t.value ≠ 0 := fun h => t.ne (Subtype.ext h)

def form := (Module.Projective.exists_dual_eq_one E t.nonzero).choose

theorem unit : t.form t.value = 1 :=
  (Module.Projective.exists_dual_eq_one E t.nonzero).choose_spec

theorem factor (x : V) : t.form (s.proj x) • t.value = s.proj x := by
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' t.v t.ne).mp t.rank
    (s.proj.rangeRestrict x)
  have h : s.proj x = c • t.value := (congrArg Subtype.val hc).symm
  rw [h,map_smul,t.unit,smul_eq_mul,mul_one]

def encode : V →ₗ[E] End E V where
  toFun v := (t.form.comp s.proj).smulRight v
  map_add' _ _ := by ext; simp [smul_add]
  map_smul' c v := by ext x; simp [smul_comm c]

theorem eval (x : V) : t.encode x t.value = x := by
  change t.form (s.proj t.v.val) • x = x
  rw [s.acts]
  change t.form t.value • x = x
  rw [t.unit,one_smul]

theorem injective : Function.Injective t.encode :=
  Function.LeftInverse.injective (g := fun a : End E V => a t.value) t.eval

theorem action (a : End E V) (x : V) : t.encode (a x) = a * t.encode x := by
  apply LinearMap.ext
  intro y
  exact (a.map_smul (t.form (s.proj y)) x).symm

theorem first (a : End E V) : t.encode (a t.value) = a * s.proj := by
  rw [t.action]
  exact congrArg (a * ·) (LinearMap.ext t.factor)

end Column
end Slice

end Corners

end GI.LogSquared.Coordinates.Native
end
