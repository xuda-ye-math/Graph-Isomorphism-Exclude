module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryEquationInside
public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryEquationHeight

@[expose] public section

/-! # Present a single graded comparison after matching the upper quotient -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
open GI.RAM.Auxiliary.SingleExponential GI.Service
namespace Primary
open GI.Auxiliary.SingleExponential.Linearization
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Blocks.Sections Double.Base GI.RAM.Auxiliary.SingleExponential.BasisRAM
namespace Equation
variable {w : Route} {s : Source w} {d : Equation s}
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
  spans := row_span_map _ _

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
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
