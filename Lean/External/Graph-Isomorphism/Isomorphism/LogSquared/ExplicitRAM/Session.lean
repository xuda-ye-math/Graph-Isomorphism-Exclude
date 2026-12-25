module

public import Isomorphism.LogSquared.ExplicitRAM.Prepare
public import Isomorphism.LogSquared.ExplicitRun
public import Isomorphism.SingleExponential.Tables.Projected

@[expose] public section

/-!
# Connecting the actual projected dialogue to the numbered table traversal

Each question on a row subgroup gives exactly one compact internal
intersection. The traversal sees its answer on the original cover.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Explicit.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Vector.Homogeneous.Terminal
open GI.Quartic.TableRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame

structure Transcript where
  d : ℕ
  m : ℕ
  C : Cover (Fin m)
  t : Tables.Input C.group
  hd : 5 ≤ d
  bound : GammaHat d C.denote
  visible : Visible C.project t
  f : Matching.Replies d
  good : ∀ j : Internal d, j.Good (f j)

namespace Transcript

variable (x : Transcript)

abbrev R := presentation x.d x.C

abbrev H := hint x.bound

abbrev Ask := Call x.d Matching.rates (x.t.measure x.R) x.C.group (x.d+x.m)

abbrev small (w : x.Ask) := x.H.request w.val w.small

def exchange (j : Internal x.d) := (j.payload.encode,j.encodeReply (x.f j))

def channel (main : GI.CFSG) : Lifted.Channel where
  d := x.d
  s := x.m
  n := x.t.measure x.R
  main := main.factors
  hd := x.hd
  G := x.C.group
  L := x.C.denote
  R := x.R
  t := x.t
  μ := x.C.project
  hg := x.bound
  hv := x.visible
  size := le_rfl
  f := Query.induced (Matching.send x.H) x.f
  script w := [x.exchange (x.small w).internal]

def play (main : GI.CFSG) :=
  Matching.solve x.H main x.hd (Nat.le_add_right _ _) x.visible

theorem sound (main : GI.CFSG) : (x.channel main).sound :=
  fun w _ => Matching.send_correct x.H w x.f (fun j _ => x.good j)

theorem calls (main : GI.CFSG) :
    (x.channel main).log = ((x.play main).requests x.f).map x.exchange := by
  unfold play Matching.solve Matching.play
  rw [Query.requests_substitute,List.map_flatMap]
  rfl

theorem result (main : GI.CFSG) :
    (x.channel main).answer = output x.C ((x.play main).run x.f) := by
  unfold play Matching.solve Matching.play
  rw [Query.run_substitute]
  rfl

end Transcript

end GI.LogSquared.Explicit.Wire
end
