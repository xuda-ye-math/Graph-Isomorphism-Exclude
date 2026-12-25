module

public import GIReduce.LogSquared.Positions.BlockSectionSize

@[expose] public section

/-! # Read a splitting on any vector already in its defining subspace -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Blocks.Sections

open GI.Position GI.Position.Batches GI.FiniteAlgebra Module

variable {A Z : Type} [Ring A] [AddCommGroup Z] [Module A Z]
    {C B X : Submodule A Z} (h : C ≤ B) (hx : Aligned C B X)

theorem origin_on {z : Z} (hz : z ∈ X) :
    (origin h hx).lift (B.mkQ z) = C.mkQ z := by
  have m : C.mkQ z ∈ (origin h hx).lift.range := by
    rw [origin_range]
    exact ⟨z,hz,rfl⟩
  obtain ⟨v,e⟩ := m
  have b := congrArg (project h) e
  rw [Split.right,project_mk] at b
  exact b ▸ e

theorem origin_value {z : Z} (hz : z ∈ X) (a : A) {u : Z ⧸ B}
    (he : a • B.mkQ z = u) :
    (origin h hx).lift u = C.mkQ (a • z) := by
  rw [← he,← map_smul,origin_on h hx (X.smul_mem a hz)]

end GI.LogSquared.Positions.Mixed.Blocks.Sections
end
