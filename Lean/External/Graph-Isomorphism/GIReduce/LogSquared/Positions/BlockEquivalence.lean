module

public import GIReduce.LogSquared.Positions.BlockMultiplicity

@[expose] public section

/-!
# Equality after transport is exactly equality on the multiplicity spaces
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Module Matrix
variable {K : Type} [Field K] {c e : ℕ}
open GI.FiniteAlgebra
variable {f : MatrixLift K c e} (hf : intertwines f) (i : Fin e)

theorem map_eq {V : Type} [AddCommGroup V] [Module K V] (g : V ≃ₗ[K] V)
    (U W : Submodule K V) :
    U.map g.toLinearMap = W ↔ ∀ v, v ∈ U ↔ g v ∈ W := by
  constructor
  · rintro rfl v
    constructor
    · intro h
      exact ⟨v,h,rfl⟩
    · rintro ⟨w,hw,he⟩
      exact g.injective he ▸ hw
  · intro h
    ext w
    obtain ⟨v,rfl⟩ := g.surjective w
    rw [← h]
    exact ⟨fun ⟨x,hx,he⟩ => g.injective he ▸ hx,fun hv => ⟨_,hv,rfl⟩⟩

theorem map_columns {U W : Submodule K (Arrays K c e)} (hu : Invariant U) (hw : Invariant W) :
    U.map f.toLinearMap = W ↔ (columns U i).map (multiplicity hf i).toLinearMap = columns W i := by
  rw [map_eq,map_eq]
  constructor
  · intro h v
    change place i v ∈ U ↔ place i (multiplicity hf i v) ∈ W
    rw [h,apply_place hf]
  · intro h M
    rw [array_iff hu i,array_iff hw i]
    exact forall_congr' fun j => by rw [h,apply_column]

theorem correction_iff (g : MatrixLift K c e) (u : (Arrays K e e)ˣ)
    {U W : Submodule K (Arrays K c e)} (hw : Invariant W) :
    U.map (g.trans (postUnit u)).toLinearMap = W ↔ U.map g.toLinearMap = W := by
  rw [map_eq,map_eq]
  apply forall_congr'
  intro M
  change (M ∈ U ↔ g M * u.val ∈ W) ↔ _
  apply iff_congr Iff.rfl
  constructor
  · intro h
    have he := hw _ h (↑u⁻¹ : Arrays K e e)
    rwa [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one] at he
  · exact fun h => hw _ h _

end Blocks

end Mixed
end GI.LogSquared.Positions
end

