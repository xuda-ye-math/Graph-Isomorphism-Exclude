module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutFrameRead

@[expose] public section

/-! # Rebuilding a simultaneous matrix comparison from individual columns -/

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
open GI.RAM.Auxiliary.SingleExponential BasisRAM
open scoped GI.LogSquared.Positions.Mixed.Stack
open Module
namespace ColumnFrame
namespace Read
variable {α : Type} {Γ : Formula.Context α} {d : α → ColumnFrame}
variable (h : Read Γ d)
include h

theorem data (r : Junction.Read Γ (fun i => (d i).a)) :
    Data Γ (fun i => (d i).transit.before) := by
  refine ⟨h.field,h.rank.mul h.dim,h.rank.mul h.rank,r.total,h.seeds,
    h.left.congr fun i => (d i).stored _,h.right.congr fun i => (d i).stored _,?_,?_⟩
  · intro β Δ e inc g x hg hx
    have w : Word Δ (fun i => Stacks.put (d (e i)).b (x i)) :=
      hx.congr fun i => ((d (e i)).stored (x i)).symm
    have v := Stacks.move (h.field.weaken inc) (h.dim.weaken inc) (h.rank.weaken inc)
      (fun i => (Ordinary.normalize (d (e i)).t.ρ).act (g i)) (h.normal r inc g hg) x w
    exact v.congr fun i => (d (e i)).stored _
  intro β Δ e inc j x hj hx
  have w : Word Δ (fun i => Stacks.put (d (e i)).b (x i)) :=
    hx.congr fun i => ((d (e i)).stored (x i)).symm
  have v := Stacks.applyUnit (h.field.weaken inc) (h.dim.weaken inc) (h.rank.weaken inc)
    x w j hj
  exact v.congr fun i => (d (e i)).stored _

end Read
end ColumnFrame
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
