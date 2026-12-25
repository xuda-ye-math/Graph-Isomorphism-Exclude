module

public import Isomorphism.LogSquared.FrameRAM.ShelfSlice

@[expose] public section

/-! # Read the quotient list by the very same transversal used in every visit -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open Blocks Blocks.Motion Blocks.Sections
namespace Bands
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    [Algebra (ZMod p) A] {M : Layer A (ZMod p) G}
open GI.LogSquared.FrameRAM.Splitting Splitting.Reduction
attribute [local instance] finiteResidue
variable {N : Subgroup G} [N.Normal] [Finite A]

namespace Record
variable [Finite G] {b : ℕ} (z : Record M N b)

local notation "P" => z.d.stage z.H
local notation "C" => Sections.Scan.values N z.check z.ok z.s z.cap
local notation "R" => Multiplicity.realizeOn M (P) z.d.basis
local notation "L" => Sections.Scan.representative N z.check z.ok z.s z.cap
local notation "B" => z.d.profile (P)


abbrev values := Sections.Scan.values N z.check z.ok z.s z.cap

omit [Finite A] [Finite G] in
theorem liftedValues (v : Stacks.Host G) :
    z.values.map (fun g => v.act (z.read g)) = z.scanned.map v.act := by
  rw [values,Sections.Scan.values,List.map_map]
  apply List.map_congr_left
  intro x hx
  exact congrArg v.act (Readings.onTails N z.check z.ok z.s z.cap x hx)

theorem kernel_eq : z.showGrade.kernel = z.reduced := rfl

end Record
end Bands

end GI.LogSquared.FrameRAM
end
