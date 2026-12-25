module

public import GIReduce.Algebra.Finite.CutLoop
public import GIReduce.Algebra.Finite.Nonunit.Run
public import GIReduce.Vector.Affine.Cuts.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

/-! # An idempotent corner represented by ambient endomorphisms -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open Module GI.FiniteAlgebra
namespace Corners
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]


structure Slice (E V : Type) [Field E] [AddCommGroup V] [Module E V] where
  proj : End E V
  idem : proj * proj = proj
  ne : proj ≠ 0

namespace Slice
variable (s : Slice E V)

abbrev U := LinearMap.range s.proj

instance : Nontrivial s.U := Submodule.nontrivial_iff_ne_bot.mpr
  (fun h => s.ne (LinearMap.range_eq_bot.mp h))

def whole (E V : Type) [Field E] [AddCommGroup V] [Module E V] [Nontrivial V] : Slice E V :=
  ⟨1,one_mul _,one_ne_zero⟩

theorem acts (x : s.U) : s.proj x.val = x.val := by
  obtain ⟨v,hv⟩ := x.property
  rw [← hv]
  exact LinearMap.congr_fun s.idem v

def lift : End E s.U →ₗ[E] End E V where
  toFun a := s.U.subtype.comp (a.comp s.proj.rangeRestrict)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def lower : End E V →ₗ[E] End E s.U where
  toFun a := s.proj.rangeRestrict.comp (a.comp s.U.subtype)
  map_add' a b := by ext x; exact map_add s.proj _ _
  map_smul' c a := by ext x; exact map_smul s.proj _ _

theorem retract (x : s.U) : s.proj.rangeRestrict x.val = x := Subtype.ext (s.acts x)

theorem lower_lift (a : End E s.U) : s.lower (s.lift a) = a := by
  apply LinearMap.ext
  intro x
  change s.proj.rangeRestrict (a (s.proj.rangeRestrict x.val)).val = a x
  rw [s.retract,s.retract]

theorem lift_inj : Function.Injective s.lift :=
  Function.LeftInverse.injective s.lower_lift

theorem lift_lower (a : End E V) :
    s.lift (s.lower a) = s.proj * a * s.proj := rfl

theorem lift_mul (a b : End E s.U) : s.lift (a*b) = s.lift a * s.lift b := by
  apply LinearMap.ext
  intro x
  change (a (b (s.proj.rangeRestrict x))).val =
    (a (s.proj.rangeRestrict (b (s.proj.rangeRestrict x)).val)).val
  rw [s.retract]

end Slice

end Corners

end GI.LogSquared.Coordinates.Native
end
