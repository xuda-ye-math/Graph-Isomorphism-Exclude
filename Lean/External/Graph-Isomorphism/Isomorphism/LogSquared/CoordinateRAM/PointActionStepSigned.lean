module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepNative

@[expose] public section

/-! # Read the signed block directly on its original slot -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Affine GI.LogSquared.Models
open GI.Vector.Source GI.Position.Batches
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace Tape
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (C : N.Chief)
    [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)
    (a : (joined C c main).I)
    [Fintype (Whole C c main (orbits C))] {n : ℕ}
    (hs : slotProduct C ^ LocalBudget.exponent ≤ n ^ sourcePower)
    (f : PolarFacts) (hd : N.dimension ≤ n)
    (x : (joined C c main).W a × (joined C c main).W a)

open Native.PreSource

open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart


open GI.Vector.Coordinates.Decompose.Effective
variable {l : List (C.activeSlots ⊕ C.otherSlots)} (hl : Listing l)

open FramePlay GI.Vector.Coordinates

local notation "R₀" => Native.original C c main a
local notation "O₀" => orbits C


omit [Fintype (Whole C c main (orbits C))] in
theorem onShard (z : (R₀).Light) (u : (R₀).Local c main O₀ (.inl z))
    (T : Physical.ActiveEnd C z.val.val)
    (h : ∀ v, (R₀).projectAt z.val.val (T v) =
      ((R₀).observed z.val.val z.property).act u ((R₀).projectAt z.val.val v))
    (v : Frame.FourthPower.Space N.powerBase.K (C.movingSpace z.val.val)) :
    (R₀).projectAt (Native.sourceSlot C c main a (.inl z)) (T v) =
      ((R₀).onBlock c main O₀ (.inl z)).act u
        ((R₀).projectAt (Native.sourceSlot C c main a (.inl z)) v) := by
  dsimp only [shard_eq,Row.onBlock]
  exact h v

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
