module

public import GIReduce.LogSquared.Positions.BlockSectionSize
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

/-! # A difference of splittings is determined by one value -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Blocks.Sections

open GI.Position GI.Position.Batches GI.FiniteAlgebra Module

namespace CyclicValues
variable {A V W : Type} [Ring A] [AddCommGroup V] [Module A V]
    [AddCommGroup W] [Module A W] (P : W →ₗ[A] V) (v : V)
    (hv : ∀ y, ∃ a : A, a • v = y)


include hv in
theorem possible (w : W) :
    (∃ f : V →ₗ[A] P.ker, (f v).val = w) ↔ P w = 0 ∧ ∀ a : A, a • v = 0 → a • w = 0 := by
  constructor
  · rintro ⟨f,rfl⟩
    refine ⟨(f v).property,fun a ha => ?_⟩
    exact congrArg Subtype.val (show a • f v = 0 from by rw [← map_smul,ha,map_zero])
  rintro ⟨hw,h⟩
  let g := LinearMap.toSpanSingleton A V v
  let t := LinearMap.toSpanSingleton A P.ker ⟨w,hw⟩
  have hg : Function.Surjective g := hv
  have ht : g.ker ≤ t.ker := fun a ha => LinearMap.mem_ker.mpr (Subtype.ext (h a ha))
  let f := (LinearMap.liftOfSurjective (M₃ := P.ker) hg) ⟨t,ht⟩
  have e : f (g 1) = t 1 := LinearMap.equivOfSurjective_apply hg ht
  refine ⟨f,?_⟩
  simpa only [g,t,LinearMap.toSpanSingleton_apply,one_smul] using congrArg Subtype.val e

end CyclicValues

end GI.LogSquared.Positions.Mixed.Blocks.Sections
end
