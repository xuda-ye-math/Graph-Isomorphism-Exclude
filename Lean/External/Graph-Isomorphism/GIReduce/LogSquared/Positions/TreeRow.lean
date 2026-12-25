module

public import GIReduce.LogSquared.Positions.TreeInside
public import GITheory.Position.Algebra.Conjugate

@[expose] public section

/-!
# The row subgroup and the algebra centralizing the corrected kernel
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
namespace Batch
variable {F V C S : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    {R : Context F S V C} {U : Submodule F V}
    (E : R.Corrections ⊤ U) (Y : Subgroup S)
    {I : Type} (W : RightAction (R.batchGroup ⊤ U) I)

def localGroup (i : I) :=
  W.stabilizer i ⊓ Y.comap (R.batchGroup ⊤ U).subtype

abbrev localAlgebra (i : I) := E.testAlgebra (localGroup Y W i)

theorem local_central {K : Subgroup S} (hc : R.Commutes K Y) (i : I) :
    localAlgebra E Y W i ≤ R.central K U := by
  change (E.testAlgebra _).toSubmodule ≤ (R.central K U).toSubmodule
  rw [E.testAlgebra_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨g,hg,a,ha,rfl⟩
  exact (R.central K U).mul_mem
    (R.restricted_central K U hc hg.2 (E.carries g)) (R.induced_central K U ha)

variable [Y.Normal] (i : I) (g : R.batchGroup ⊤ U)

theorem local_conj (l : R.batchGroup ⊤ U) (hl : l ∈ localGroup Y W i) :
    g⁻¹*l*g ∈ localGroup Y W (W.act i g) := by
  refine ⟨?_,Subgroup.Normal.conj_mem' inferInstance l.val hl.2 g.val⟩
  have he : W.act i l = i := hl.1
  change W.act (W.act i g) (g⁻¹*l*g) = W.act i g
  rw [W.act_mul,W.act_mul,W.act_inv,he]

theorem transport_operator {a : RowEnd F U} (ha : a ∈ localAlgebra E Y W i) :
    (↑(E.lift g)⁻¹ : RowEnd F U) * a * (E.lift g).val ∈
      localAlgebra E Y W (W.act i g) :=
  E.unitSection.conjugate_span (local_conj Y W i g) ha

end Batch

end Mixed
end GI.LogSquared.Positions
end

