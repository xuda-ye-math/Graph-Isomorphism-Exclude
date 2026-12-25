module

public import GIReduce.LogSquared.Positions.BlockMotionRealize
public import GIReduce.LogSquared.Positions.BlockInside

@[expose] public section

/-!
# Rectangular coordinates of the actual band after the common cut
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

open Sections
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    {N : Subgroup G} [N.Normal]
    [Algebra (ZMod p) A] (M : Layer A (ZMod p) G)

abbrev lower := M.action.quotient (C := Sections.cut M.band) (M.action.stable_cut M.stable)
abbrev band := M.band.map (Sections.cut M.band).mkQ

theorem stable : (lower M).Stable (band M) := by
  intro g
  rw [lower,band,M.action.quotient_move,M.stable g]

abbrev bandAction := (lower M).inside (stable M)

theorem annihilates (a : A) (ha : a ∈ Ring.jacobson A) (v : band M) :
    a • v = 0 := by
  obtain ⟨x,hx,hv⟩ := v.property
  apply Subtype.ext
  change a • v.val = 0
  have h : a • x ∈ Ring.jacobson A • M.band := Submodule.smul_mem_smul ha hx
  rw [M.killed] at h
  rw [← hv,← map_smul,show a • x = 0 from h,map_zero]

def bandChart (P : Presentation p M.action.twist N) :
    ArrayChart (bandAction M) P := by
  let _ : Finite M.W := Module.finite_of_finite (ZMod p)
  letI : Finite (M.W ⧸ Sections.cut M.band) := Finite.of_surjective _ (Sections.cut M.band).mkQ_surjective
  exact realize (U := bandAction M) P (annihilates M)

abbrev topAction := M.action.quotient (C := radical A M.W)
  (M.action.stable_rad (M.action.stable_of_le (fun _ => le_top)))

def topChart (P : Presentation p M.action.twist N) :
    ArrayChart (topAction M) P := by
  let _ : Finite M.W := Module.finite_of_finite (ZMod p)
  letI : Finite (M.W ⧸ radical A M.W) := Finite.of_surjective _ (radical A M.W).mkQ_surjective
  apply realize
  intro a ha z
  have h : a • z ∈ Ring.jacobson A • (⊤ : Submodule A (M.W ⧸ radical A M.W)) :=
    Submodule.smul_mem_smul ha Submodule.mem_top
  rw [semisimple_top] at h
  exact h

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

