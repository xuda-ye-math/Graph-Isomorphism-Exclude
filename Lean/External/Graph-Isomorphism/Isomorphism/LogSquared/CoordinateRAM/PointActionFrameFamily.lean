module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionFrameBundle
public import Isomorphism.LogSquared.CoordinateRAM.PointActionScaleFixed

@[expose] public section

/-! # Group the passage and its entry identity before specializing the grid -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module GI.LogSquared.Coordinates.FrameScale
open GI.RAM.First.Quartic.Inflation.Affine
namespace FramePlay
open TensorEntry

structure Family {F A : Type} [Field F] (z : A → Grid F)
    (p : ∀ a, (z a).X → Prop) where
  scale : ∀ a, (z a).X → Fˣ
  atSlot : ∀ a x, p a x → Passage F ((z a).width x) ((z a).width ((z a).origin x))
  value : ∀ a x (h : p a x) r s,
    (atSlot a x h).entry r s = ((z a).rescale (scale a)).value x r s

end FramePlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
