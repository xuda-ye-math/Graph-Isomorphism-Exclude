module

public import GIReduce.LogSquared.Positions.TreeCutStripPlan

@[expose] public section

/-!
# A nonzero fixed leading array forces every pure correction to be trivial
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {F V W R G : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup R] [Module F R] [Group G]

theorem move_nonzero {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ a : (End F R)ˣ, a.val x = y := by
  let i := LinearEquiv.toSpanNonzeroSingleton F R x hx
  let j := LinearEquiv.toSpanNonzeroSingleton F R y hy
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq (i.symm.trans j)
  have eq := hg (i 1)
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at eq
  refine ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv g,?_⟩
  change g x = y
  simpa only [i,j,LinearEquiv.toSpanNonzeroSingleton_apply,one_smul] using eq.symm

variable (x : R →ₗ[F] V) (hn : x ≠ 0)
    (hf : ∀ a : (End F R)ˣ, x.comp a.val = x)

include hn hf in
theorem rigid_injective : Function.Injective x := by
  apply (injective_iff_map_eq_zero x).mpr
  intro v hv
  by_contra h
  apply hn
  refine LinearMap.ext fun y => ?_
  by_cases hy : y = 0
  · subst y; exact map_zero x
  obtain ⟨a,ha⟩ := move_nonzero (F := F) h hy
  rw [← ha]
  exact (LinearMap.congr_fun (hf a) v).trans hv

include hn hf in
theorem no_units (a : (End F R)ˣ) : a = 1 :=
  Units.ext (LinearMap.ext fun v =>
    rigid_injective x hn hf (LinearMap.congr_fun (hf a) v))

include hn hf in
theorem no_shear (d : W →ₗ[F] R) (hd : x.comp d = 0) : d = 0 :=
  LinearMap.ext fun w =>
    rigid_injective x hn hf ((LinearMap.congr_fun hd w).trans (map_zero x).symm)

end Cut

end Mixed
end GI.LogSquared.Positions
end

