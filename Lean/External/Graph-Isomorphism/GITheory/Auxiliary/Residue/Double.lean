module

public import GITheory.Auxiliary.Residue.Commutant

@[expose] public section

/-!
# Recovering the right multiplication algebra

Any map commuting with the commutant commutes with every left
multiplication, so its value at one determines it. Projecting the
regular module onto the coefficient algebra places that value in the
coefficient algebra itself.
-/

noncomputable section

namespace GI.Auxiliary.Residue.Commutant

open Module MulOpposite

variable {F M : Type*} [Field F] [Ring M] [Algebra F M] (C : Subalgebra F M)

def summand : Submodule Cᵐᵒᵖ M where
  carrier := C
  zero_mem' := C.zero_mem
  add_mem' := C.add_mem
  smul_mem' c _ h := C.mul_mem h c.unop.property

def centralizes (f : End F M) := ∀ t ∈ algebra C, t*f = f*t

theorem regular {f : End F M} (h : centralizes C f) :
    f = LinearMap.mulRight F (f 1) := by
  ext x
  have e := LinearMap.congr_fun (h _ (contains C x)) 1
  change x*f 1 = f (x*1) at e
  rw [mul_one] at e
  exact e.symm

theorem coefficient [IsSemisimpleRing C] {f : End F M} (h : centralizes C f) : f 1 ∈ C := by
  obtain ⟨V,hV⟩ := exists_isCompl (summand C)
  let π := (summand C).projectionOnto V hV
  let l := (summand C).subtype.comp π
  have e : l 1 = 1 := congrArg Subtype.val
    (Submodule.projectionOnto_apply_of_mem_left hV (x := 1) C.one_mem)
  have eh : l (f 1) = f (l 1) := LinearMap.congr_fun (h _ (inclusion C l).property) 1
  rw [e] at eh
  exact eh ▸ (show l (f 1) ∈ C from (π _).property)

theorem double [IsSemisimpleRing C] (f : End F M) :
    centralizes C f ↔ ∃ c ∈ C, f = LinearMap.mulRight F c := by
  refine ⟨fun h => ⟨_,coefficient C h,regular C h⟩,?_⟩
  rintro ⟨c,hc,rfl⟩ t ht
  exact LinearMap.ext fun x => (criterion C).mp ht x c hc

theorem right_iff [IsSemisimpleRing C] (x : M) :
    centralizes C (LinearMap.mulRight F x) ↔ x ∈ C := by
  rw [double]
  refine ⟨fun ⟨c,hc,h⟩ => ?_,fun hx => ⟨x,hx,rfl⟩⟩
  have he : 1*x = 1*c := LinearMap.congr_fun h 1
  rw [one_mul,one_mul] at he
  exact he.symm ▸ hc

end GI.Auxiliary.Residue.Commutant
