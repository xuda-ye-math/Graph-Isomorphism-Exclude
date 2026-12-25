module

public import GIReduce.LogSquared.Positions.TreeDualImageLayer

@[expose] public section

/-! # The primary and central conditions only depend on the joint kernel -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup Function
open GI.Abelian.Heavy.Normalizer GI.Service
open scoped _root_.Classical
variable {G H K Q : Type} [Group G] [Group H] [Group K] [Group Q]
    {p M : ℕ} {f : G →* H} {g : G →* K} {δ : G →* Q}

theorem ImageLayer.of_kernel (hf : ImageLayer f δ p M)
    (e : g.ker = f.ker) : ImageLayer g δ p M where
  primary := hf.primary
  inside := by rw [e]; exact hf.inside
  central := by rw [e]; exact hf.central
  mass := by rw [e]; exact hf.mass

end GI.LogSquared.Positions.Mixed.Passive.DualAxis
end
