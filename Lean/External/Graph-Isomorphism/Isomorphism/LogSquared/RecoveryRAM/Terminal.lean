module

public import Isomorphism.LogSquared.RecoveryRAM.Chart

@[expose] public section

/-! # The actual coordinate comparison on a chief leaf -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.RecoveryPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation GI.Faithful.Ordinary
open GI.Bound GI.LogSquared.Feedback GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.Quartic
open scoped IsMulCommutative


structure ServiceJob where
  port : Sweep.Port
  p : ℕ
  [prime : Fact p.Prime]
  s : ℕ
  P : Type
  [finite : Fintype P]
  [eqP : DecidableEq P]
  N : GI.Vector.Affine.Frame.{0,0,0} p P port.d
  act : N.G →* Perm s
  view : Affine.Descent.View N act
  hg : GammaHat port.d N.G
  e : ℕ
  n : ℕ
  hb : N.Bounds n
  hn : n ≤ Track.Cost.extent port.j e ^ 130
  origin : Chief.FromCover N n
  D : N.Chief
  settled : GI.Vector.Affine.Frame.Chief.Settled D
  main : GI.CFSG
  covers : CoverFacts
  polar : PolarFacts
  v : ℕ
  t : ℕ
  A : Equations.Service (N.available hg) port.F port.c port.w port.u (Top.capacity port.j e) v t
  split : Table.Local.Split (N.available hg)
  fee : ℕ

attribute [instance] ServiceJob.prime ServiceJob.finite ServiceJob.eqP

namespace ServiceJob
variable (y : ServiceJob)

/-- Forget the solver, the price and the auxiliary group presentation. -/
def toChart : ChiefJob where
  d := y.port.d
  p := y.p
  s := y.s
  P := y.P
  N := y.N
  act := y.act
  view := y.view
  D := y.D
  main := y.main
  covers := y.covers
  polar := y.polar
  size := Equations.rowsBound y.port.j y.e
  dimension := y.hb.dimension.trans (VectorRoute.within y.hn (by decide))
  slots := Top.slots y.D y.main y.origin
    ((Nat.le_self_pow (by decide : 6 ≠ 0) y.n).trans (VectorRoute.within y.hn (by decide)))

abbrev T := y.N.available y.hg
abbrev Q := Top.prepare y.D y.covers y.main y.polar y.hg y.hb y.hn y.origin
abbrev row := Elimination.row y.N.coords.tests
abbrev job := Affine.Principal.zeroJob y.N
abbrev size := Equations.rowsBound y.port.j y.e

variable (q : y.N.VectorPair)
abbrev run := Top.run y.hg y.Q y.A y.fee q
abbrev input := (y.Q q).input
abbrev call := (y.A (y.input q) (y.Q q).small).body
abbrev output := y.port.output (y.call q)

end ServiceJob

end GI.LogSquared.Wide.Wire.RecoveryPlay
end
