module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryExtend
public import Isomorphism.LogSquared.FrameRAM.PlaneExtensionAction

@[expose] public section

/-! # Apply an extended action from the prime columns of the original lifts -/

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
namespace Ordinary

variable {α : Type} {Γ : Formula.Context α} {s : α → Session}
    {d : ∀ i, Ordinary (s i)}

theorem Read.extend (u : Read Γ d) {e : ∀ i, (d i).d.Extension}
    (he : Plane.Extension.Visible Γ (d := fun i => (d i).d) e) :
    Read Γ (s := s) (fun i => (d i).extend (e i)) := by
  refine ⟨u.src,he.flat u.left,he.flat u.right,?_⟩
  intro β Δ f inc g x hg hx
  have T := (he.pull inc).expanded (fun i => ((d (f i)).ρ.act (g i)).toLinearMap)
    ((u.pull inc).linear g hg)
  exact T.apply x hx

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
