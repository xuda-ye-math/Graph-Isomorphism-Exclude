module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepReading
public import Isomorphism.LogSquared.CoordinateRAM.PointActionFrameRowSlot

@[expose] public section

/-! # Expose the step lookup at each original grid index -/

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
open GI.Vector.Coordinates
local notation "R₀" => Native.original C c main a
local notation "O₀" => orbits C
local notation "D₀" => scanned C c main a (ready C c main hs a)

variable (g : Element (board C c main a hs)) (z : (rowGrid C c main a hs hl g).X)
    (h : movable C c main a z)
local notation "x₀" => Native.number C c main a (Subtype.mk z h)
local notation "b₀" => repBlock C c main a hs (Subtype.mk z h)
local notation "w₀" => moveAt C c main a hs hl g z h

theorem stepGrid
    (m : Fin ((board C c main a hs).locals (.inl x₀)).length)
    (hm : g.val.base (g.val.outer (.inl x₀)) =
      (((board C c main a hs).locals (.inl x₀)).get m).val)
    (r : Fin (w₀).target.m) (s : Fin (w₀).source.m) :
    ∃ k : Fin (blockListAt C c main a b₀).length,
      ∃ i j : Fin (blockWidth C c main a b₀), k.val = m.val ∧ i.val = r.val ∧ j.val = s.val ∧
        (w₀).target.rep.repr ((w₀).step ((w₀).source.rep s)) r =
          blockEntry C c main a b₀ k i j :=
  rowStepReading C c main a hs hl g (Subtype.mk z h) m hm r s

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
