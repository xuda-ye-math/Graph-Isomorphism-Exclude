module

public import GIReduce.LogSquared.Positions.TreeDualImageEndpoint

@[expose] public section

/-!
# Extension reflects the exact set of transporters for any two subspaces
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Function GI.FiniteAlgebra GI.LogSquared.Classical.Natural Module Polynomial
variable {F V G H : Type} [Field F] [AddCommGroup V] [Module F V] [Group G] [Group H]
    (A : ProjectiveRight F G V) (f : G →* H) {n : ℕ}
variable (E : Type) [Field E] [Algebra F E]

open scoped TensorProduct

theorem change_map (u : End F V) (U : Submodule F V) :
    (U.baseChange E).map (u.baseChange E) = (U.map u).baseChange E := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap,Submodule.baseChange_le_iff_le_comap]
    intro x hx
    change u.baseChange E (1 ⊗ₜ[F] x) ∈ (U.map u).baseChange E
    rw [LinearMap.baseChange_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem _ (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)
  · rw [Submodule.baseChange_le_iff_le_comap]
    rintro _ ⟨x,hx,rfl⟩
    exact Submodule.mem_map.mpr ⟨_,Submodule.tmul_mem_baseChange_of_mem (1 : E) hx,
      LinearMap.baseChange_tmul _ _ _⟩

theorem extend_spaces (U W : Submodule F V) (g : G) :
    (extendAction A E).subspaces.act (U.baseChange E) g = W.baseChange E ↔
      A.subspaces.act U g = W := by
  change (U.baseChange E).map ((A.act g).toLinearMap.baseChange E) = _ ↔
    U.map (A.act g).toLinearMap = W
  rw [change_map]
  exact ⟨Submodule.baseChange_injective,congrArg (Submodule.baseChange E)⟩

theorem extended_translate (U W : Submodule F V) (L : Subgroup G) (x : L) (g : G) :
    ((extendAction A E).comap L.subtype).subspaces.act (U.baseChange E) x =
      (A.subspaces.act W g⁻¹).baseChange E ↔ A.subspaces.act U (x.val*g) = W := by
  change (extendAction A E).subspaces.act (U.baseChange E) x.val = _ ↔ _
  rw [extend_spaces,RightAction.act_mul]
  constructor
  · intro h
    rw [h,← RightAction.act_mul,inv_mul_cancel,RightAction.act_one]
  · intro h
    rw [← h,← RightAction.act_mul,mul_inv_cancel,RightAction.act_one]

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

