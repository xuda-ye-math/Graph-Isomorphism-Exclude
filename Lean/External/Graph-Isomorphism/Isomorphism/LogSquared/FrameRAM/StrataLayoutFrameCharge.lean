module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutFrameData
public import Isomorphism.LogSquared.FrameRAM.ColumnMatrix

@[expose] public section

/-! # One scalar-kernel request costs field degree times rank times dimension -/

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
variable {c : α → Control} {w N U : α → ℕ}

theorem compare (r : Junction.Read Γ (fun i => (d i).a)) (hn : Num Γ N) (f : α → Policy)
    (access : ∀ i, Board.Warrant (d i).a.q (c i) (w i) (N i) (U i))
    (bound : ∀ i, (d i).m ≤ U i) :
    Response Γ c w f (fun i => (d i).m) (fun i => (d i).act)
      (fun i => {g | (d i).t.ρ.subspaces.act (d i).t.x.range g = (d i).t.y.range}) :=
  Response.change
    (Transit.pay (t := fun i => (d i).transit) r (h.data r) hn f access
      (fun i => (d i).pos) bound (fun i => (d i).small)
      (fun i => Node.Column.matrix (F := (d i).F) (V := Fin (d i).t.n → (d i).F) (d i).t.r)
      (fun i => (d i).faithful))
    (fun i => (d i).exact)

end Read
end ColumnFrame
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
