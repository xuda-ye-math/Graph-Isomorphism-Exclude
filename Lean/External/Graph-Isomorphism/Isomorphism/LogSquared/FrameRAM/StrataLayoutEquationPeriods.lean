module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationCentral
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationTranslations

@[expose] public section

/-! # Translations are the kernel elements with identity linear part -/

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
variable {s : Session} (d : Equation s)

abbrev periods := s.f.ker ⊓ d.ρ.left.ker
abbrev inner := d.ρ.left.ker.subgroupOf s.f.ker

theorem stationary (g : s.G) : g ∈ d.ρ.left.ker ↔ d.ρ.act g = LinearMap.id := by
  rw [← Subgroup.inv_mem_iff,MonoidHom.mem_ker]
  constructor
  · intro e
    apply LinearMap.ext
    intro x
    have h := DFunLike.congr_fun e x
    rw [LinearRight.left_apply,inv_inv] at h
    exact h
  intro h
  apply LinearEquiv.ext
  intro x
  rw [LinearRight.left_apply,inv_inv,h]
  rfl

theorem quiet : GI.Vector.Affine.Kills d.ρ d.periods := by
  intro g hg x
  rw [(d.stationary g).mp hg.2]
  rfl

theorem period_cost (h : d.Central) : d.inner.index ≤ s.M := by
  have sub : s.δ.ker ≤ d.ρ.left.ker := by
    intro g hg
    rw [d.stationary,h.agreement g 1 ((MonoidHom.mem_ker.mp hg).trans (map_one s.δ).symm)]
    exact d.ρ.act_one_op
  have q := Subgroup.relIndex_le_of_le_left (L := s.f.ker) sub (by
    exact Subgroup.index_ne_zero_of_finite)
  exact q.trans ((Subgroup.relIndex_ker s.f.ker s.δ).le.trans s.layer.mass)

theorem periods_map : d.inner.map s.f.ker.subtype = d.periods := by
  ext g
  constructor
  · rintro ⟨t,h,rfl⟩
    exact ⟨t.property,h⟩
  intro h
  exact ⟨⟨g,h.1⟩,h.2,rfl⟩
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
