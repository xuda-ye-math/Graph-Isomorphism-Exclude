module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationHeight
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationInside
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationRestrict

@[expose] public section

/-! # Recover the next nontrivial linear layer as an affine correction -/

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
abbrev imageAt := (d.level (j+1)).map (d.level j).mkQ

theorem image_stable : (d.layer j).up.ρ.Stable (d.imageAt j) := by
  intro g
  change ((d.level (j+1)).map (d.level j).mkQ).map ((d.layer j).up.ρ.act g) = _
  have he : ((d.layer j).up.ρ.act g).comp (d.level j).mkQ =
      (d.level j).mkQ.comp (d.ρ.act g) := rfl
  erw [← Submodule.map_comp,he,Submodule.map_comp,
    show (d.level (j+1)).map (d.ρ.act g) = d.level (j+1) from d.normal (j+1) g]
  rfl

abbrev partialEq := (d.layer j).up.tail c

def band : Slice (d.partialEq j c) where
  U := d.imageAt j
  stable g := d.image_stable j (g : Tail.group c).val
  rows := (d.layers (j+1)).map (d.level j).mkQ
  spans := row_span_map (d.layers (j+1)) (d.level j).mkQ

variable (hc : answers (some c) = (d.layer (j+1)).up.fibre)
include hc
theorem band_contains : (d.band j c).Contains where
  values g := ⟨_,tail_values c (d.layer (j+1)) hc g,rfl⟩
  target := ⟨_,tail_target c (d.layer (j+1)) hc,by
    change (d.level j).mkQ (d.ρ.act c.rep⁻¹ d.y + d.f c.rep⁻¹) =
      ((d.layer j).up.ρ.act c.rep⁻¹ ((d.layer j).up.y)) + (d.layer j).up.f c.rep⁻¹
    rw [map_add]
    rfl⟩

theorem band_silent : ((d.band j c).inside (d.band_contains j c hc)).silent := by
  intro g hg v
  have k : (g : Tail.group c).val ∈ s.f.ker := hg
  apply Subtype.ext
  obtain ⟨x,hx,he⟩ := (show v.val ∈ d.imageAt j from v.property)
  change (d.layer j).up.ρ.act g.val v.val = v.val
  rw [← he]
  exact (Submodule.Quotient.eq (d.level j)).mpr (d.fixed j x hx g.val k)
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
