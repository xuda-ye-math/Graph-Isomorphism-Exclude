module

public import GIReduce.LogSquared.Positions.BlockMotionBand

@[expose] public section

/-!
# Projecting a submodule onto a block and isolating it in the original module
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

namespace ArrayChart
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    {N : Subgroup G} [N.Normal]
    {Z : Type} [AddCommGroup Z] [Module A Z] [Module (ZMod p) Z]
    {U : Sections.Cover A (ZMod p) G Z} {P : Presentation p U.twist N}
    (R : ArrayChart U P) (i : Fin P.n) (X : Submodule A Z)

def chunk : Submodule (P.D.K i) (R.Block i) where
  carrier := {x | ∃ z ∈ X, R.coord z i = x}
  zero_mem' := ⟨0,X.zero_mem,by rw [map_zero]; rfl⟩
  add_mem' := by
    rintro _ _ ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
    exact ⟨z+w,X.add_mem hz hw,by rw [map_add]; rfl⟩
  smul_mem' := by
    rintro a _ ⟨z,hz,rfl⟩
    obtain ⟨b,hb⟩ := P.coefficient_onto i (Matrix.scalar _ a)
    exact ⟨b • z,X.smul_mem _ hz,by rw [R.right,hb,times_scalar]⟩

theorem invariant : Invariant (R.chunk i X) := by
  rintro _ ⟨z,hz,rfl⟩ B
  obtain ⟨b,hb⟩ := P.coefficient_onto i B
  exact ⟨b • z,X.smul_mem _ hz,by rw [R.right,hb]⟩

theorem put_mem (x : R.Block i) : R.put i x ∈ X ↔ x ∈ R.chunk i X := by
  constructor
  · exact fun h => ⟨_,h,R.at_put i x⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨a,ha⟩ := project_surjective P.chart (Pi.single i 1)
    rw [← R.mask i a ha]
    exact X.smul_mem _ hz

theorem reconstruct (z : Z) : ∑ j, R.put j (R.coord z j) = z := by
  apply R.coord.injective
  rw [map_sum]
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j,R.at_put]
  · intro l _ h
    rw [put,LinearEquiv.apply_symm_apply,Pi.single_eq_of_ne (Ne.symm h)]
  · simp

theorem mem_all (z : Z) : z ∈ X ↔ ∀ j, R.coord z j ∈ R.chunk j X := by
  refine ⟨fun h j => ⟨_,h,rfl⟩,fun h => ?_⟩
  rw [← R.reconstruct z]
  exact X.sum_mem fun j _ => (R.put_mem j X _).mpr (h j)

end ArrayChart

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

