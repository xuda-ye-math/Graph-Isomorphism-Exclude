module

public import Isomorphism.LogSquared.RelativeRAM.Table.Raw
public import Isomorphism.LogSquared.TerminalRAM.Relations
public import Isomorphism.LogSquared.VectorRAM.Recursive
public import GIReduce.Bound.LogSquared.TerminalEntry.AtOrigin

@[expose] public section

/-! # Root data for the visible table service -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 1100000
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.RelativeEntry

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Tasks
open GI.RAM.First.Quartic.Inflation GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear GI.Quartic.Large.Linear.Jobs.VectorRAM
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal GI.Vector.Homogeneous.Relative
open GI.LogSquared.Feedback GI.Tables GI.Tables.Fixed
open GI.LogSquared.Wide.Wire.Payload GI.LogSquared.Wide.Wire.RelativeRun
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : ℕ}
variable {main : GI.CFSG} {r : Rates}

/-- All presentations are taken over the original permutation domain. -/
structure Door (x : WideEnd.Scene e) (r : Rates) where
  gateway : TerminalEntry.Gateway x.S.terminal x.a.x.F x.a.c x.a.w x.a.u x.a.n
  envelope : OneSided.Envelope (presentation x.N) x.d x.a.n
  large : max GI.LogSquared.Models.orderPower 32 ≤ x.a.w+1
  work : ℕ
  calls : ℕ
  hw : Hierarchy.price .work r x.a.n x.a.fee ≤ work
  hq : Hierarchy.price .calls r x.a.n x.a.fee ≤ calls

namespace Door
variable {x : WideEnd.Scene e} (p : Door x r)

def tables (main : GI.CFSG) :
    TerminalEntry.TablesAt x.a.x.F x.a.c x.a.w x.a.u x.size x.a.n p.work p.calls
      x.N x.y.problem.denote :=
  TerminalEntry.tables p.gateway x.a.fee main p.large r x.hd p.envelope p.hw p.hq x.size

abbrev FrameOf (x : WideEnd.Scene e) := GI.Vector.Affine.Frame.{0,0} x.parent.p x.parent.P x.d
abbrev Sub (x : WideEnd.Scene e) (M : FrameOf x) := Subframe x.N x.y.problem.denote M

variable {M : FrameOf x} (i : Sub x M)

def atlas (p : Door x r) (i : Sub x M) : Atlas where
  X := x.a.port
  G := x.N.G
  s := Fintype.card x.parent.P
  k := x.d + Fintype.card x.parent.P
  hk := Nat.le_add_right _ _
  R := presentation x.N
  L := x.y.problem.G
  μ := x.y.problem.denote
  T := x.S.terminal
  fee := x.a.fee
  h := p.gateway
  env := p.envelope
  A := M.G
  E := TerminalEntry.scope i
  entry := i.full
  numbered := rfl
  good := x.a.valid

def task (p : Door x r) (i : Sub x M) (v : Tables.Input M.G)
    (hv : Visible (x.y.problem.denote.comp i.into) v)
    (hc : v.measure (presentation M) ≤ x.a.n) : (p.atlas i).Task :=
  ⟨v,hv,by change v.rows ≤ x.a.n; have := (v.header (presentation M)).trans hc; omega,p.large,x.hd⟩

end Door

end GI.LogSquared.Wide.Wire.RelativeEntry
end
