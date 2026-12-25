module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepCell

@[expose] public section

/-! # The local step uses the group at the scanned representative -/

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
local notation "D₀" => scanned C c main a (ready C c main hs a)

variable (g : Element (board C c main a hs)) (v : Subtype (movable C c main a))
local notation "x₀" => Native.number C c main a v
local notation "b₀" => SlotOrbit.embed D₀ (SlotOrbit.kind D₀ x₀)
local notation "w₀" => rowPassage C c main a hs hl g v

theorem stepAtRep (u : (R₀).Local c main O₀ b₀)
    (hu : g.val.base (g.val.outer (.inl x₀)) =
      OrbitTable.insert D₀ ((R₀).Local c main O₀) ((D₀).kind x₀) u)
    (r : Fin (w₀).target.m) (s : Fin (w₀).source.m) :
    ∃ i j : Fin (blockWidth C c main a b₀), i.val = r.val ∧ j.val = s.val ∧
      (w₀).target.rep.repr ((w₀).step ((w₀).source.rep s)) r =
        blockValue C c main a b₀ u i j := by
  obtain ⟨t,ht,k⟩ := FrameScale.orbit_column
    (I := C.activeSlots ⊕ C.otherSlots) (narrow C c main a) D₀ (place C c main a)
    (place_step C c main a) (movable C c main a) (Native.number C c main a)
    (number_place C c main a) (R₀).labels ((R₀).Local c main O₀)
    (atPosition C c main a) (pinned C c main a) (slotCell C c main a) g v u hu s
  obtain ⟨i,j,hi,hj,w⟩ := oldStep C c main a b₀ u r t
  refine ⟨i,j,hi,hj.trans ht,?_⟩
  exact (congrArg (fun z => (w₀).target.rep.repr z r) k).trans w

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
