module

public import Isomorphism.LogSquared.FrameRAM.PlaneFrame

@[expose] public section

/-! # Build a stack of independent columns from the given generating list -/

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
open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Positions GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.ShortRead
namespace Plane
variable {p : α → ℕ} [∀ i, Fact (p i).Prime] {d : ∀ i, Plane (p i)}
variable {u v : ∀ i, (d i).Flat} (h : Display Γ u)
include h

theorem Display.frame {r : α → ℕ} (hr : Num Γ r) (ok : ∀ i, (u i).inside.width = r i) :
    Word Γ (fun i => Stacks.put (d i).b ((u i).frame (ok i))) := by
  apply Stacks.pack h.scalars.field h.chart.size hr
  intro β Δ e inc j l hj hl
  let k := fun i => (finCongr (ok (e i))).symm (j i)
  have a := h.pull inc
  have b := a.inside.basisVector (j := k) hj
  have c := a.embed.apply _ b
  exact (a.toRead.coord (j := l) c hl).congr fun i =>
    congrArg (vector (d (e i)).b) ((u (e i)).column (ok (e i)) (j i) (l i)).symm
end Plane

end Node

end GI.LogSquared.FrameRAM
end
