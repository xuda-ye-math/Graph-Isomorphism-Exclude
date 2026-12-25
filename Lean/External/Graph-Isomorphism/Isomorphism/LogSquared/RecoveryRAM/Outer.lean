module

public import Isomorphism.LogSquared.RecoveryRAM.Link

@[expose] public section

/-! # Restoring the original group after the last chief calculation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.RecoveryPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


open GI.RAM.First.Quartic.Inflation
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Ordinary GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.Bound GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.RAM.Quartic
open ProjectedPlay
open GI.RAM.First.Quartic.Inflation.Affine.Induced

open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native GI.Vector.Source
open GI.Position.Batches

namespace Link
variable {z : ProjectedPlay.Route} (a : Link z)

def board : Board where
  port := z.port
  p := z.p
  s := z.s
  P := Fin z.s
  N := z.N
  x := z.x
  act := z.T.action
  view := z.view
  hg := z.T.classBound
  n := z.n
  hb := z.bounds
  simple := z.simple
  C := a.L.last
  work := z.fee + Track.Cost.workFee z.port.j (Top.rate z.e scalarCoefficient tracePower) + z.v
  calls := z.t
  B := Top.provide a.leaf.hg a.leaf.Q a.inner z.fee
    (fun x => Top.charged a.leaf.hg a.leaf.hb a.leaf.hn x (a.leaf.Q x))
  v := z.v
  t := z.t
  A := a.outer
  split := a.outerSplit
  fee := a.L.charge + z.fee

def Matches := ∀ q, z.B.run q = a.board.solve.run q

end Link

end GI.LogSquared.Wide.Wire.RecoveryPlay
end
