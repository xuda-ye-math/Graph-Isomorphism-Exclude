module

public import GIReduce.LogSquared.Coordinates.SliceDrop
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! # The corner basis uses only the supplied ambient rows and probes -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open Module GI.FiniteAlgebra
namespace Corners
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]


theorem field_rank [Nontrivial V] (h : IsField (End E V)) : finrank E V = 1 := by
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one E hx
  apply (finrank_eq_one_iff_of_ne_zero' x hx).mpr
  intro y
  refine ⟨f y,?_⟩
  have hh := LinearMap.congr_fun (h.mul_comm (f.smulRight x) (f.smulRight y)) x
  simpa only [mul_apply_eq_comp,LinearMap.smulRight_apply,hf,one_smul] using hh

namespace Slice
variable (s : Slice E V)
variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) E]
    [Module (ZMod p) V] [IsScalarTower (ZMod p) E V]
    (b : Coordinates (ZMod p) (End E V))

def coords : Coordinates (ZMod p) (End E s.U) where
  gens := b.gens.map (s.lower.restrictScalars (ZMod p))
  tests := b.tests.map (fun w => w.comp (s.lift.restrictScalars (ZMod p)))
  spans := by
    rw [Coordinates.rowSpan_image,b.spans,Submodule.map_top,LinearMap.range_eq_top]
    exact fun a => ⟨_,s.lower_lift a⟩
  separates a h := by
    apply s.lift_inj
    rw [map_zero]
    exact b.separates _ fun w hw => h _ (List.mem_map.mpr ⟨w,hw,rfl⟩)

abbrev detect := Nonunit.run (s.coords b).elimBasis

end Slice

end Corners

end GI.LogSquared.Coordinates.Native
end
