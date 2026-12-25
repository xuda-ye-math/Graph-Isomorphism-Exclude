module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquation

@[expose] public section

/-! # Stable quotients of a prime-field equation -/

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

structure Slice {s : Session} (d : Equation s) where
  U : Submodule (ZMod s.p) d.V
  stable : d.ρ.Stable U
  rows : List d.V
  spans : rowSpan (ZMod s.p) rows = U

namespace Slice
variable (c : Slice d)

abbrev basis := FactorSpace.basis d.b c.rows c.spans
abbrev rep := FactorSpace.sectionMap d.b c.rows c.spans

theorem project (g : s.G) (v : d.V) : (d.ρ.quotient c.U c.stable).act g (c.U.mkQ v) =
    c.U.mkQ (d.ρ.act g v) := rfl

def up : Equation s where
  V := d.V ⧸ c.U
  n := (GI.Auxiliary.Radical.Space.basis d.b c.rows c.spans).1
  b := c.basis
  E := {
    linear := d.ρ.quotient c.U c.stable, delta := fun g => c.U.mkQ (d.f g),
    law := by
      intro g t
      dsimp only
      rw [show d.f (g*t) = d.ρ.act t (d.f g) + d.f t from d.E.law g t,map_add,c.project]
    target := c.U.mkQ d.y }

theorem up_iff (g : s.G) : g ∈ c.up.fibre ↔ d.f g - d.y ∈ c.U :=
  Submodule.Quotient.eq c.U

theorem action (g : s.G) : c.up.ρ.act g =
    c.U.mkQ.comp ((d.ρ.act g).comp c.rep) := by
  apply LinearMap.ext
  intro x
  have eq : c.U.mkQ (c.rep x) = x := GI.Auxiliary.Radical.Space.right d.b c.rows c.spans x
  exact (congrArg (c.up.ρ.act g) eq.symm).trans (c.project g (c.rep x))

theorem silent (h : d.silent) : c.up.silent := by
  intro g hg x
  obtain ⟨v,rfl⟩ := c.U.mkQ_surjective x
  exact (c.project g v).trans (congrArg _ (h g hg v))

end Slice
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
