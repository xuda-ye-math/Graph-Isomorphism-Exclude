module

public import GIReduce.LogSquared.Positions.FieldInput

@[expose] public section

/-!
# Subfield implementation of the full auxiliary service without a field oracle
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

variable {K : Type} [Field K] [Algebra K F] {e : ℕ}
    (b : Basis (Fin e) K F) (aux : GI.Auxiliary.Solver.{0,0} K)

def extend : GI.Auxiliary.Solver.{0,0} F := by
  intro S X _ _ _ _ V C _ _ _ _ _ _ q
  letI : Algebra K C := Algebra.compHom C (algebraMap K F)
  letI : IsScalarTower K F C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Module K (End F V) := Module.compHom _ (algebraMap K F)
  letI : IsScalarTower K F (End F V) := IsScalarTower.of_compHom _ _ _
  letI : IsScalarTower K Cᵐᵒᵖ (End F V) :=
    ⟨fun k c T => smul_assoc (algebraMap K F k) c T⟩
  let z := aux (convert K b q)
  exact ⟨z.answer,z.sound.trans (convert_exact K b q),z.short⟩

end SpanField

end Mixed
end GI.LogSquared.Positions
end

