module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionWholeProjected

@[expose] public section

/-! # Evaluate the underlying slot before substituting a job -/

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
theorem whole_eq (z : Whole C c main O₀) :
    Native.sourceSlot C c main a (.inr z) = z.val := rfl

omit [Fintype (Whole C c main (orbits C))] in
theorem shard_eq (z : (R₀).Light) :
    Native.sourceSlot C c main a (.inl z) = z.val.val := rfl

omit [Fintype (Whole C c main (orbits C))] in
theorem onWhole (z : Whole C c main O₀) (u : Row.WholeGroup c main O₀ z)
    (T : Physical.ActiveEnd C z.val)
    (h : ∀ v, (R₀).projectAt z.val (T v) =
      ((R₀).keptAction c main O₀ z).act u ((R₀).projectAt z.val v))
    (v : Frame.FourthPower.Space N.powerBase.K (C.movingSpace z.val)) :
    (R₀).projectAt (Native.sourceSlot C c main a (.inr z)) (T v) =
      ((R₀).onBlock c main O₀ (.inr z)).act u
        ((R₀).projectAt (Native.sourceSlot C c main a (.inr z)) v) := by
  dsimp only [whole_eq,Row.onBlock]
  exact h v

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
