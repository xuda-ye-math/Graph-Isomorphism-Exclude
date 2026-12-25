module

public import GIReduce.LogSquared.Positions.BlockMotionOperators
public import GIReduce.LogSquared.Positions.BlockProjected
public import GIReduce.LogSquared.Positions.TreeInner

@[expose] public section

/-!
# The residual subgroup acts by inner twists on the whole row algebra
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

open Batch Operators GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {F V C S : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    {R : Context F S V C} {U : Submodule F V}
    (E : R.Corrections ⊤ U) (Y : Subgroup S)
    {I : Type} (W : RightAction (R.batchGroup ⊤ U) I)
    (i : I)

variable [Y.Normal] {T : Type} [Group T] (π : S →* T) (hπ : π.ker = Y)
    (τ : (projection W i π).range → W.stabilizer i)
    (hτ : Function.RightInverse τ (projection W i π).rangeRestrict)


theorem of_projection [Finite U] (k : Type) [Field k] [Algebra k F] [Module k U]
    [IsScalarTower k F U] (K : Subgroup S) (hc : R.Commutes K Y)
    (hk : ∀ z : R.batchGroup ⊤ U, z.val ∈ K → E.coeff z = 1) :
    Law (cover (system E Y W i π hπ τ hτ) k).twist
      (Batch.residual K ((R.batchGroup ⊤ U).subtype.comp (W.stabilizer i).subtype)
        (projection W i π).rangeRestrict) := by
  apply of_system
  intro g hg
  obtain ⟨h,hh,he⟩ := hg
  obtain ⟨v,hv⟩ := same_image E Y W i π hπ (τ g) h
    (congrArg Subtype.val ((hτ g).trans he.symm))
  refine ⟨v,conjugation_inner _ (E.lift h.val) (E.lift (τ g).val) v hv ?_⟩
  exact fun _ ha => kernel_commutes E Y W i hc h.val hh (hk h.val hh) ha

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

