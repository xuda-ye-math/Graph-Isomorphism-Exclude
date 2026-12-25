module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationPeriods

@[expose] public section

/-! # Quotient out exactly the translations which preserve every vector linearly -/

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
open GI.Vector.Affine
variable {s : Session} {d : Equation s}

variable (d : Equation s) (l : List s.G) (e : listGroup l = d.periods)
abbrev periodValues := l.map d.f
abbrev offsets := translations d.ρ d.f d.E.law d.periods d.quiet

include e in
theorem period_span : rowSpan (ZMod s.p) (d.periodValues l) = d.offsets := by
  have sub : listGroup l ≤ d.periods := e.le
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hv
    exact ⟨g,sub (Subgroup.subset_closure hg),rfl⟩
  rintro _ ⟨g,hg,rfl⟩
  have hx : g ∈ listGroup l := e.ge hg
  clear hg
  let T := rowSpan (ZMod s.p) (d.periodValues l)
  change d.f g ∈ T
  unfold listGroup at hx
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact row_mem (List.mem_map_of_mem hx)
  | one => rw [d.ρ.cocycle_one d.f d.E.law]; exact T.zero_mem
  | mul x y _ hy ha hb =>
    rw [translated d.ρ d.f d.E.law _ d.quiet x (sub hy)]
    exact T.add_mem ha hb
  | inv x hx ha =>
    have e := translated d.ρ d.f d.E.law _ d.quiet x⁻¹ (sub hx)
    rw [inv_mul_cancel,d.ρ.cocycle_one d.f d.E.law] at e
    rw [eq_neg_of_add_eq_zero_left e.symm]
    exact T.neg_mem ha

theorem offset_stable : d.ρ.Stable (d.offsets) := by
  have sub (g : s.G) : (d.offsets).map (d.ρ.act g) ≤ d.offsets := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨g⁻¹*x*g,Subgroup.Normal.conj_mem' inferInstance _ hx _,
      conjugated d.ρ d.f d.E.law _ d.quiet g hx⟩
  intro g
  refine le_antisymm (sub g) ?_
  intro x hx
  exact ⟨d.ρ.act g⁻¹ x,sub g⁻¹ ⟨x,hx,rfl⟩,by rw [← d.ρ.act_mul,inv_mul_cancel,d.ρ.act_one]⟩

def trim (he : listGroup l = d.periods) : Slice d := ⟨d.offsets,d.offset_stable,(d.periodValues l),d.period_span l he⟩
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
