module

public import Isomorphism.LogSquared.DisplacementRAM.Head
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Zero
public import GIReduce.Bound.LogSquared.Equations.Projected

@[expose] public section

/-! # One projected affine job with its actual vector and table services -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ProjectedPlay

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

structure Route where
  port : Sweep.Port
  p : ℕ
  [prime : Fact p.Prime]
  s : ℕ
  N : GI.Vector.Affine.Frame.{0,0,0} p (Fin s) port.d
  x : GI.Vector.Affine.Job N
  T : Numbered port.d s N.G
  gens : T.gens = N.gens
  view : Affine.Descent.View N T.action
  split : Table.Local.Split T
  work : ℕ
  calls : ℕ
  B : Equations.Linear N port.F port.c port.w port.u work calls
  e : ℕ
  v : ℕ
  t : ℕ
  A : Equations.Service T port.F port.c port.w port.u (Equations.rowsBound port.j e) v t
  fee : ℕ
  simple : N.action.Simple
  n : ℕ
  bounds : N.Bounds n
  within : n ≤ Track.Cost.extent port.j e ^ 130

attribute [instance] Route.prime

namespace Route
variable (z : Route)

abbrev solve (main : GI.CFSG) := (Equations.projectedSolve (e := z.e) z.x z.T z.B z.A z.fee main
  z.simple z.bounds z.within (congrArg List.length z.gens)).run

abbrev reply := Solvable.reply z.T.action
abbrev compare (a b : z.N.V) := z.B.compare a b
abbrev zero (a b : z.N.V) := a = 0 ∨ b = 0

def source (w : z.x.Seed) : Marked.Source where
  p := z.p
  d := z.port.d
  m := z.s
  P := Fin z.s
  N := z.N
  act := z.T.action
  view := z.view
  x := z.x
  w := w

end Route

end GI.LogSquared.Wide.Wire.ProjectedPlay
end
