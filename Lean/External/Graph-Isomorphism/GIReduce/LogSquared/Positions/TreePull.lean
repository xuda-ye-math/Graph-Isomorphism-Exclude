module

public import GIReduce.LogSquared.Positions.TreeSpaces
public import GITheory.Position.Batches.Pull

@[expose] public section

/-!
# Transporting a row algebra in both directions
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

variable [Y.Normal] (i : I) (g : R.batchGroup ⊤ U)

theorem pull_local : localAlgebra E Y W (W.act i g) ≤
    (localAlgebra E Y W i).comap (pull (E.carries g)).toAlgHom := by
  apply E.pull_test
  intro l hl
  refine ⟨Subgroup.mem_top _,fun h => ?_⟩
  have hm := local_conj Y W (W.act i g) g⁻¹ l hl
  rw [W.act_inv,inv_inv] at hm
  exact hm

theorem pull_row (a : RowEnd F U) (x : U) :
    (E.lift g).val.unop ((pull (E.carries g) a).unop x) =
      a.unop ((E.lift g).val.unop x) := by
  apply Subtype.ext
  rw [E.lift_apply]
  exact pull_intertwine _ _ _

theorem map_stable {P : Submodule F U} (h : Stable (localAlgebra E Y W i) P) :
    Stable (localAlgebra E Y W (W.act i g)) (P.map (E.lift g).val.unop) := by
  rintro a ha _ ⟨x,hx,rfl⟩
  exact ⟨_,h _ (pull_local E Y W i g ha) _ hx,pull_row E g a x⟩

theorem map_generated (x : U) :
    (generated (localAlgebra E Y W i) x).map (E.lift g).val.unop =
      generated (localAlgebra E Y W (W.act i g)) ((E.lift g).val.unop x) := by
  ext y
  rw [Submodule.mem_map,generated_iff]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨a,ha,rfl⟩ := (generated_iff _ _ _).mp hz
    exact ⟨_,transport_operator E Y W i g ha,by
      rw [← row_mul,← mul_assoc,← mul_assoc,Units.mul_inv,one_mul,row_mul]⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,(generated_iff _ _ _).mpr ⟨_,pull_local E Y W i g ha,rfl⟩,
      pull_row E g a x⟩

end Batch

end Mixed
end GI.LogSquared.Positions
end

