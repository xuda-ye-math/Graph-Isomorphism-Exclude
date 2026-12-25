module

public import Isomorphism.LogSquared.ProjectedRAM.Solve
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Conjugation
public import GIReduce.Bound.LogSquared.VectorRoute.Recover

@[expose] public section

/-! # A restricted vector calculation and the original table service -/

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


structure Board where
  port : Sweep.Port
  p : ℕ
  [prime : Fact p.Prime]
  s : ℕ
  P : Type
  [finite : Fintype P]
  [eqP : DecidableEq P]
  N : GI.Vector.Affine.Frame.{0,0,0} p P port.d
  x : GI.Vector.Affine.Job N
  act : N.G →* Perm s
  view : Affine.Descent.View N act
  hg : GammaHat port.d N.G
  n : ℕ
  hb : N.Bounds n
  simple : N.action.Simple
  C : N.Restriction
  work : ℕ
  calls : ℕ
  B : Equations.Linear C.child port.F port.c port.w port.u work calls
  v : ℕ
  t : ℕ
  A : Equations.Service (N.available hg) port.F port.c port.w port.u (n^12) v t
  split : Table.Local.Split (N.available hg)
  fee : ℕ

attribute [instance] Board.prime Board.finite Board.eqP

namespace Board
variable (b : Board)

abbrev T := b.N.available b.hg

def child : PairStage where
  port := b.port
  p := b.p
  s := b.s
  P := b.P
  N := b.C.child
  x := Affine.Principal.zeroJob b.C.child
  act := b.act.comp b.C.embed
  view := Affine.Induced.view b.view b.C
  work := b.work
  calls := b.calls
  B := b.B

abbrev solve := VectorRoute.recover b.C b.B b.hg b.hb b.A b.simple b.fee

def parent : PairStage where
  port := b.port
  p := b.p
  s := b.s
  P := b.P
  N := b.N
  x := b.x
  act := b.act
  view := b.view
  work := b.fee + (b.N.dimension^2*b.work+b.v)
  calls := b.N.dimension^2*b.calls+b.t
  B := b.solve

end Board

end GI.LogSquared.Wide.Wire.RecoveryPlay
end
