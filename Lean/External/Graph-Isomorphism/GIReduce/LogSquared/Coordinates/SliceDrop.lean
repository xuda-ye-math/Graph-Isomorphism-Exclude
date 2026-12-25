module

public import GIReduce.LogSquared.Coordinates.Slice

@[expose] public section

/-! # A singular element of the corner strictly decreases the projected dimension -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open Module GI.FiniteAlgebra
namespace Corners
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]


namespace Slice
variable (s : Slice E V) [FiniteDimensional E V]

theorem strict (a : End E s.U) (ha : ¬IsUnit a) :
    LinearMap.range (s.lift a) < s.U := by
  refine lt_of_le_not_ge ?_ ?_
  · rintro _ ⟨x,rfl⟩
    exact (a (s.proj.rangeRestrict x)).property
  intro h
  apply ha
  rw [LinearMap.isUnit_iff_range_eq_top,LinearMap.range_eq_top]
  intro x
  obtain ⟨y,hy⟩ := h x.property
  exact ⟨s.proj.rangeRestrict y,Subtype.ext hy⟩

omit [FiniteDimensional E V] in
theorem lift_ne (a : End E s.U) (ha : a ≠ 0) : s.lift a ≠ 0 :=
  fun h => ha (s.lift_inj (h.trans (map_zero _).symm))

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) E]
    [Module (ZMod p) V] [IsScalarTower (ZMod p) E V]
    (b : Coordinates (ZMod p) (End E V))

def collapse (x : End E V) (hx : x ≠ 0) : Slice E V := by
  let _ : IsSemisimpleRing (End E V) := IsSemisimpleRing.moduleEnd E V
  have he := Cut.inner_correct b x
  refine ⟨x * Cut.inner b x,?_,?_⟩
  · rw [← mul_assoc,he]
  · intro h
    exact hx (he.symm.trans (by rw [h,zero_mul]))

theorem collapse_le (x : End E V) (hx : x ≠ 0) :
    (collapse b x hx).U ≤ LinearMap.range x := by
  rintro _ ⟨v,rfl⟩
  exact ⟨Cut.inner b x v,rfl⟩

theorem drop (a : End E s.U) (ha : a ≠ 0) (hn : ¬IsUnit a) :
    finrank E (collapse b (s.lift a) (s.lift_ne a ha)).U < finrank E s.U :=
  Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_lt (collapse_le b _ _) (s.strict a hn))

end Slice

end Corners

end GI.LogSquared.Coordinates.Native
end
