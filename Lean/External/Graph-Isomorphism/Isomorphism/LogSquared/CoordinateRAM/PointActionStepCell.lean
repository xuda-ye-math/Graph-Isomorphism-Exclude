module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionFrameRow
public import Isomorphism.LogSquared.CoordinateRAM.PointActionPinnedValue
public import Isomorphism.LogSquared.CoordinateRAM.PointRanks
public import GIReduce.LogSquared.Coordinates.FrameOrbitColumn

@[expose] public section

/-! # Return the local action to the old quotient basis -/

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

variable (b : Native.positions C c main a)

abbrev blockWidth := activeWidth C c main a (Native.sourceSlot C c main a b)

abbrev blockValue (u : (R₀).Local c main O₀ b) (r s : Fin (blockWidth C c main a b)) :=
  let w := activeBasis C c main a (Native.sourceSlot C c main a b)
  w.repr (((R₀).onBlock c main O₀ b).act u (w s)) r

omit [Fintype (Whole C c main (orbits C))] in
theorem oldStep (u : (R₀).Local c main O₀ b)
    (r s : Fin (slotCell C c main a (place C c main a b)).1) :
    ∃ i j : Fin (blockWidth C c main a b), i.val = r.val ∧ j.val = s.val ∧
      (slotCell C c main a (place C c main a b)).2.repr
        ((atPosition C c main a b).act u ((slotCell C c main a (place C c main a b)).2 s)) r =
        blockValue C c main a b u i j := by
  have e := surviving_cell C c main a _ (unchanged C c main a b)
  refine ⟨Fin.cast (congrArg Sigma.fst e) r, Fin.cast (congrArg Sigma.fst e) s, rfl, rfl, ?_⟩
  exact TensorEntry.carried_value (Native.identify C _ c main a (unchanged C c main a b))
    (activeBasis C c main a _) (slotCell C c main a _) e ((R₀).onBlock c main O₀ b) u r s

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
