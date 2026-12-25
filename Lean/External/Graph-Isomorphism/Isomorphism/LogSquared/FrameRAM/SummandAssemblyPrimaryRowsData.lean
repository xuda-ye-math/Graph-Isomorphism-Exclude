module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryRowsRectangle

@[expose] public section

/-! # All group and coefficient operations on the rectangular request -/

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
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Blocks.Sections GI.RAM.Auxiliary.SingleExponential.BasisRAM
open scoped GI.LogSquared.Positions.Mixed.Stack
open Double.Base
namespace Rows
variable {w : α → Route} {s : ∀ i, Source (w i)} {d : ∀ i, Equation (s i)}
  {r : ∀ i, Rows (d i)}
attribute [local instance] Equation.finite Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower
namespace Read
variable (h : Read Γ r)
include h

theorem decode (x : ∀ i, (Fin (r i).count → ZMod (w i).p) →ₗ[ZMod (w i).p] (d i).V)
    (hx : Word Γ (fun i => (r i).piece.node.put (x i))) :
    BasisRAM.Map Γ (fun i => (r i).dom) (fun i => (d i).b) x :=
  h.domain.linearMap h.data.base x (hx.congr fun i => ((r i).stored (x i)).symm)

theorem rectangle : Data Γ (fun i => (r i).piece.node) := by
  refine ⟨Homogeneous.ground h.data.base.prime,h.data.base.size.mul h.count,
    h.count.mul h.count,h.data.source.m,h.data.source.src,
    (h.expand _ h.xs).congr fun i => (r i).stored _,
    (h.expand _ h.ys).congr fun i => (r i).stored _,?_,?_⟩
  · intro β Δ e inc g x hg hx
    have t := (h.pull inc).decode x hx
    exact (t.thenMap (h.data.action inc g hg)).packed.congr fun i => (r (e i)).stored _
  intro β Δ e inc j x hj hx
  have v := h.pull inc
  have t := v.decode x hx
  have a := v.domain
  have u := a.linearMap a (fun i => (r (e i)).ring (j i)) ((a.linear a).entry j hj)
  exact (u.thenMap t).packed.congr fun i => (r (e i)).stored _

end Read
end Rows
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
