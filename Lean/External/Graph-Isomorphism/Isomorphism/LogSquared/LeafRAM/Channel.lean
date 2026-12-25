module

public import Isomorphism.LogSquared.LeafRAM.Ticket

@[expose] public section

/-! # An adaptive matching channel on the original faithful domain -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Models
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.LogSquared.CoreRAM
open GI.Vector.Affine.Frame.Chief
open GI.RAM.Quartic.Aligned.Common

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {k : ℕ}
variable (main : GI.CFSG) (c : CoverFacts) (pol : PolarFacts)

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical
open GI.FiniteAlgebra GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Coordinates.Decompose.Effective

open GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Coordinate
open GI.Vector.Coordinates

open GI.Vector.Homogeneous.Terminal
open GI.Quartic.TableRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame
open GI.LogSquared.Feedback

structure Session (k : ℕ) where
  t : Ticket k
  f : Matching.Replies t.x.d
  ok : ∀ j : Internal t.x.d, j.Good (f j)

namespace Session
variable (x : Session k)

abbrev n := (x.t.table main c pol).measure x.t.number
abbrev Ask := Call x.t.x.d Matching.rates (x.n main c pol) x.t.x.N.G
  (x.t.x.d + x.t.x.s)

abbrev small (w : x.Ask main c pol) := x.t.hint.request w.val w.small

def exchange (j : Internal x.t.x.d) := (j.payload.encode,j.encodeReply (x.f j))

def channel : Lifted.Channel where
  d := x.t.x.d
  s := x.t.x.s
  n := x.n main c pol
  main := main.factors
  hd := x.t.hd
  G := x.t.x.N.G
  L := x.t.x.N.G
  R := x.t.number
  t := x.t.table main c pol
  μ := x.t.ident
  hg := x.t.bound
  hv := x.t.visible main c pol
  size := le_rfl
  f := Query.induced (Matching.send x.t.hint) x.f
  script w := [x.exchange (x.small main c pol w).internal]

theorem sound : (x.channel main c pol).sound :=
  fun w _ => Matching.send_correct x.t.hint w x.f (fun j _ => x.ok j)

def log := ((x.t.play main c pol).requests x.f).map x.exchange

abbrev fixed := x.t.restore main c pol x.f x.ok

theorem calls : (x.channel main c pol).log = x.log main c pol := by
  unfold log Ticket.play Matching.solve Matching.play
  rw [Query.requests_substitute,List.map_flatMap]
  rfl

theorem same_reply {G : Type} [Group G] {m : ℕ} (u : G →* Perm m) (a : GI.Tables.Answer G) :
    ShortRead.Pullback.reply u a = Solvable.reply u a := rfl

theorem result :
    (x.channel main c pol).answer = Solvable.reply x.t.x.act ((x.t.play main c pol).run x.f) := by
  unfold Ticket.play Matching.solve Matching.play
  rw [Query.run_substitute,Lifted.Channel.answer,same_reply]
  apply congrArg (Solvable.reply x.t.x.act)
  rfl

end Session

end GI.LogSquared.Wide.Wire.LeafPlay
end
