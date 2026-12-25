module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationUp

@[expose] public section

/-! # The remaining equation inside a returned stabilizer -/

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
open Blocks.Sections
variable (d : Equation s) (c : GeneratorCoset s.G)

abbrev moved (g : s.G) := (d.ρ.affine d.f d.E.law).act d.y g⁻¹

theorem translate (g t : s.G) : g*t ∈ d.fibre ↔ d.f g = d.moved t := by
  change d.f (g*t) = d.y ↔ _
  rw [show d.f (g*t) = d.ρ.act t (d.f g) + d.f t from d.E.law g t]
  exact ((d.ρ.affine d.f d.E.law).act_eq_iff (d.f g) d.y t).trans eq_comm

def tail : Equation (s.tail c) where
  V := d.V
  space := d.space
  n := d.n
  b := d.b
  E := show Cut.Equation (ZMod s.p) (Tail.group c) d.V from {
    linear := {
      act := fun g => d.ρ.act (g : Tail.group c).val
      act_one := d.ρ.act_one
      act_mul := fun g t => d.ρ.act_mul g.val t.val }
    delta := fun g => d.f g.val
    law := fun g t => d.E.law g.val t.val
    target := d.moved c.rep }

theorem tail_eq : (d.tail c).fibre = s.onto c ⁻¹' d.fibre := by
  ext g
  exact (d.translate (g : Tail.group c).val c.rep).symm

variable {d : Equation s} (u : Slice d)

theorem on_coset (hc : answers (some c) = u.up.fibre)
    (g : Tail.group c) : d.f g.val - d.moved c.rep ∈ u.U := by
  have a := u.up.translate g.val c.rep
  have t : g.val*c.rep ∈ u.up.fibre := by
    rw [← hc]
    exact (mul_mem_rightSet _ _ _).mpr g.property
  have e : u.up.moved c.rep = u.U.mkQ (d.moved c.rep) := by
    change (d.ρ.quotient u.U u.stable).act c.rep⁻¹ (u.U.mkQ d.y) +
      u.U.mkQ (d.f c.rep⁻¹) = u.U.mkQ (d.ρ.act c.rep⁻¹ d.y + d.f c.rep⁻¹)
    rw [u.project,map_add]
  exact (Submodule.Quotient.eq u.U).mp ((a.mp t).trans e)

theorem tail_target (hc : answers (some c) = u.up.fibre) :
    d.moved c.rep ∈ u.U := by
  have a := on_coset c u hc 1
  rw [Subgroup.coe_one,d.ρ.cocycle_one d.f d.E.law,zero_sub] at a
  exact u.U.neg_mem_iff.mp a

theorem tail_values (hc : answers (some c) = u.up.fibre) (g : Tail.group c) :
    d.f g.val ∈ u.U := by
  have z := u.U.add_mem (on_coset c u hc g) (tail_target c u hc)
  rwa [sub_add_cancel] at z

theorem necessary : d.fibre ⊆ u.up.fibre := by
  intro g hg
  exact congrArg u.U.mkQ hg
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
