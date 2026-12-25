module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationSeries

@[expose] public section

/-! # Descend to an invariant factor with the translated target -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout
open GI.RAM.Auxiliary.SingleExponential
open GI.FiniteAlgebra.Dispatch GI.Position.Batches.Mixed
open GI.FiniteAlgebra Module
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup GI.LogSquared.Wide.Wire GI.RadicalFree
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
open Blocks.Sections Double.Base GI.RAM.Auxiliary.SingleExponential.BasisRAM
namespace Equation
variable {s : Session} {d : Equation s}
variable (d : Equation s) (j : ℕ) (c : GeneratorCoset s.G)
abbrev part := (d.spanAt (j+1)).map (d.spanAt j).mkQ

theorem part_stable : (d.chief j).up.ρ.Stable (d.part j) := by
  intro g
  change ((d.spanAt (j+1)).map (d.spanAt j).mkQ).map ((d.chief j).up.ρ.act g) = _
  have he : ((d.chief j).up.ρ.act g).comp (d.spanAt j).mkQ =
      (d.spanAt j).mkQ.comp (d.ρ.act g) := rfl
  erw [← Submodule.map_comp,he,Submodule.map_comp,
    show (d.spanAt (j+1)).map (d.ρ.act g) = d.spanAt (j+1) from d.keeps (j+1) g]
  rfl

abbrev remainder := (d.chief j).up.tail c

def quotientPart : Slice (d.remainder j c) where
  U := d.part j
  stable g := d.part_stable j (g : Tail.group c).val
  rows := (d.moves.series (j+1)).rows.map (d.spanAt j).mkQ
  spans := by
    have a := row_span_map (d.moves.series (j+1)).rows (d.spanAt j).mkQ
    erw [(d.moves.series (j+1)).spans] at a
    exact a

variable (hc : answers (some c) = (d.chief (j+1)).up.fibre)
include hc
theorem quotient_contains : (d.quotientPart j c).Contains where
  values g := ⟨_,tail_values c (d.chief (j+1)) hc g,rfl⟩
  target := ⟨_,tail_target c (d.chief (j+1)) hc,by
    change (d.spanAt j).mkQ (d.ρ.act c.rep⁻¹ d.y + d.f c.rep⁻¹) =
      ((d.chief j).up.ρ.act c.rep⁻¹ ((d.chief j).up.y)) + (d.chief j).up.f c.rep⁻¹
    erw [map_add]
    rfl⟩
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
