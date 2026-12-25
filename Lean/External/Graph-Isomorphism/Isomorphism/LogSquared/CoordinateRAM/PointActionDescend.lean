module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionCalls

@[expose] public section

/-! # Descend a product of local endomorphisms through a tensor quotient -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}


open Module GI.Vector.Coordinates
open scoped TensorProduct
namespace TensorEntry
variable {F X : Type} [Field F] {V : X → Type}
    [∀ x, AddCommGroup (V x)] [∀ x, Module F (V x)]
    (P : ∀ x, Pieces F (V x)) (a : Pieces.Label P)

theorem descendProduct (A : ∀ x, End F (V x))
    (U : ∀ x, End F ((P x).W (a x)))
    (h : ∀ x v, (P x).q (a x) (A x v) = U x ((P x).q (a x) v))
    (z : ⨂[F] x, V x) :
    Pieces.project P a (PiTensorProduct.map A z) =
      PiTensorProduct.map U (Pieces.project P a z) := by
  have e : (Pieces.project P a).comp (PiTensorProduct.map A) =
      (PiTensorProduct.map U).comp (Pieces.project P a) := by
    unfold Pieces.project
    rw [← PiTensorProduct.map_comp,← PiTensorProduct.map_comp]
    exact congrArg PiTensorProduct.map (funext fun x => LinearMap.ext (h x))
  exact LinearMap.congr_fun e z

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
