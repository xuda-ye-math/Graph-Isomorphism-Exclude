module

public import GIReduce.LogSquared.Positions.ScalarLift

@[expose] public section

/-!
# Compute the row algebra from generators without enumerating the stabilizer
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.FiniteAlgebra Module MulOpposite

namespace Scalar
attribute [local instance] Atlas.rightModule Atlas.rightTower

variable {F V H : Type} [Field F] [AddCommGroup V] [Module F V] [Group H]
    {D : Context F H V F} {M : Subgroup H} {U : Submodule F V}
    (E : D.Corrections M U)

theorem identity (g : D.batchGroup M U) :
    (regular E).action.act g 1 = (E.lift g).val :=
  one_mul _

theorem orbit (L : Subgroup (D.batchGroup M U)) :
    (regular E).orbitSpan L 1 = (E.testAlgebra L).toSubmodule := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,rfl⟩
    rw [identity]
    exact E.lift_mem hg
  rw [E.testAlgebra_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨g,hg,a,ha,rfl⟩
  obtain ⟨d,hd⟩ := (induced_iff F U a).mp ha
  rw [scale hd]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g,hg,identity E g⟩)

variable [DecidableEq F] {k : ℕ} (b : Basis (Fin k) F U)
    (gs : List (D.batchGroup M U))

def coordinates := (regular E).spanRows (rowEndBasis b) gs 1

theorem basis_rows {L : Subgroup (D.batchGroup M U)} (hg : listGroup gs = L) :
    let vs := coordinates E b gs
    vs.length ≤ k*k ∧ LinearIndependent F vs.get ∧
      rowSpan F vs = (E.testAlgebra L).toSubmodule := by
  rw [← orbit]
  exact (regular E).spanRows_correct (rowEndBasis b) gs 1 hg

end Scalar

end Mixed
end GI.LogSquared.Positions
end

