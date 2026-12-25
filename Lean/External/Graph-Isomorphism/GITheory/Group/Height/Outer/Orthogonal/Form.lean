module

public import GITheory.Group.Height.Outer.Orthogonal.Basic

@[expose] public section

/-!
# The quadratic form and its polar pairing in the axis chart

The form is the orthogonal sum of a hyperbolic plane and the tail R.
Each component of a vector is detected by pairing against that summand.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal QuadraticMap

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]

def modelQ (R : QuadraticForm F Z) : QuadraticForm F (Model F Z) :=
  let p := LinearMap.fst F (F × F) Z
  linMulLin ((LinearMap.fst F F F).comp p) ((LinearMap.snd F F F).comp p) +
    R.comp (LinearMap.snd F (F × F) Z)

theorem modelQ_apply (R : QuadraticForm F Z) (v : Model F Z) :
    modelQ R v = form R v := rfl

theorem modelQ_polar (R : QuadraticForm F Z) (v w : Model F Z) :
    polar (modelQ R) v w = v.1.1 * w.1.2 + v.1.2 * w.1.1 + polar R v.2 w.2 := by
  simp only [polar,modelQ_apply,form,Prod.fst_add,Prod.snd_add]
  ring

theorem modelQ_pair (R : QuadraticForm F Z) (v w : Model F Z) :
    (modelQ R).polarBilin v w = v.1.1 * w.1.2 + v.1.2 * w.1.1 + R.polarBilin v.2 w.2 := by
  rw [polarBilin_apply_apply,polarBilin_apply_apply,modelQ_polar]

theorem modelQ_nondeg {R : QuadraticForm F Z} (hr : Regular R) :
    (modelQ R).polarBilin.Nondegenerate := by
  have aux (v : Model F Z) (hv : ∀ w, (modelQ R).polarBilin v w = 0) : v = 0 := by
    have hx : v.1.1 = 0 := by simpa [modelQ_polar,right] using hv (right F Z)
    have hy : v.1.2 = 0 := by simpa [modelQ_polar,left] using hv (left F Z)
    have hz : v.2 = 0 := hr.nondeg.1 _ fun z => by
      simpa [modelQ_polar] using hv ((0,0),z)
    exact Prod.ext (Prod.ext hx hy) hz
  exact ⟨aux,fun v h => aux v fun w => by
    rw [polarBilin_apply_apply,polar_comm,← polarBilin_apply_apply,h]⟩

end GI.Height.OuterBudget.Quad
