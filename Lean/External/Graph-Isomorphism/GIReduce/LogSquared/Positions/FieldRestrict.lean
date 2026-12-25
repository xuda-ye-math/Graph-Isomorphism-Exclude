module

public import GIReduce.LogSquared.Positions.FieldConjugate

@[expose] public section

/-!
# Restriction to a subfield after removal of the projective scalar
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module MulOpposite
namespace SpanField
variable {F S V C : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (D : Context F S V C)

variable (K : Type) [Field K] [Algebra K F] [Algebra K C]
    [Module K (End F V)] [IsScalarTower K F (End F V)]
    [IsScalarTower K Cᵐᵒᵖ (End F V)]

def overBase : Context K S (End F V) C where
  action := {
    act := fun g => ((onEnd D).action.act g).restrictScalars K
    act_mul g h := ⟨1,fun T => by
      rw [Units.val_one,one_smul]
      exact D.action.conj_mul g h T⟩ }
  one := (onEnd D).one
  commutes := (onEnd D).commutes

theorem overBase_iff (U W : Submodule F V) (g : S) :
    (overBase D K).aligns ((ProjectiveRight.intoSpace U).restrictScalars K)
      ((ProjectiveRight.intoSpace W).restrictScalars K) g ↔ D.aligns U W g := by
  rw [← onEnd_iff D U W g]
  unfold Context.aligns
  apply exists_congr
  intro c
  change Submodule.map (((onEnd D).move g c).toLinearMap.restrictScalars K) _ = _ ↔ _
  rw [← Submodule.restrictScalars_map,(Submodule.restrictScalars_injective K F (End F V)).eq_iff]

end SpanField

end Mixed
end GI.LogSquared.Positions
end

