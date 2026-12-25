module

public import GITheory.Auxiliary.Residue.Obstruction

@[expose] public section

/-!
# Every implementation carries the radical image

The two radical images depend only on the evaluations. Their
transport is therefore one necessary condition for all elements
of the group, even when the implementing isomorphism varies.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra TensorProduct
open scoped Pointwise

variable {F D : Type*} [Field F] [AddCommGroup D] [Module F D]
variable {G : Type*} [Group G]
variable {W X : Type*} [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]

namespace Rule

variable (P : Rule F G D (End F W) (End F X))

theorem Implements.necessary {g : G} {f : W →ₗ[F] X} (hf : P.Implements g f) :
    (Radical.space P.subject).map f = Radical.space P.target := by
  have h : P.spatial g := ⟨_,hf⟩
  obtain ⟨u,hu,_⟩ := extension_iff.mp h.coherent
  exact Radical.moves u f hf.1 fun t => hf.all _ (hu.graph t)

end Rule

variable {H M : Type*} [Group H] [Ring M] [Algebra F M] [Finite M]

namespace Family

variable {E : Family F G M} {B : Family F H M} {u : Mˣ}
    [IsSemisimpleRing E.coeff] [IsSemisimpleRing B.coeff]

theorem forced {g : G × H} {p v : Mˣ} (hp : E.allows g.1 p) (hv : B.allows g.2 v)
    (he : p = v*u) :
    (Radical.space (E.rule B u).subject).map (LinearMap.mulRight F p.val) =
      Radical.space (E.rule B u).target := by
  have hv' : B.allows g.2 (p*u⁻¹) := by rw [he,mul_inv_cancel_right]; exact hv
  exact ((E.pair B u g p).mpr ⟨hp,hv'⟩).necessary

end Family

end GI.Auxiliary.Residue
