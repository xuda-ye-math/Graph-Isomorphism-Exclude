module

public import Isomorphism.LogSquared.FrameRAM.MultiplicityRank

@[expose] public section

/-! # An equivariant and separating encoding with any ordered band basis -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM GI.RAM.Quartic.Elimination
namespace Multiplicity

open Blocks Blocks.Motion Blocks.Sections
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    {N : Subgroup G} [N.Normal] [Algebra (ZMod p) A] (M : Layer A (ZMod p) G)
    {P : Motion.Presentation p M.action.twist N} (R : ArrayChart (bandAction M) P)

def encodeBand :
    Encoding P.D (QuotientGroup.mk' N) (bandAction M).spaces
      (R.parts (piece M M.left)) (R.parts (piece M M.right))
      M.slices (slice M.band M.left) (slice M.band M.right) where
  read X := R.parts (X.submoduleOf (band M))
  left := rfl
  right := rfl
  equivariant i g := by
    change R.part _ (((lower M).move _ g).submoduleOf (band M)) =
      (bandAction M).move (R.part i _) g
    rw [inside_read M (slice_le M M.left) g]
    exact R.part_move rfl _
  carrier := {X | X ≤ band M}
  source := slice_le M _
  target := slice_le M _
  stable := fun _ hx => within M hx
  separates := by
    intro X hx Y hy he
    have hm := R.separates (X.submoduleOf (band M)) (Y := Y.submoduleOf (band M))
      (fun l => congrFun he l)
    exact (ambient hx).symm.trans ((congrArg (Submodule.map (band M).subtype) hm).trans
      (ambient hy))

end Multiplicity

end GI.LogSquared.FrameRAM
end
