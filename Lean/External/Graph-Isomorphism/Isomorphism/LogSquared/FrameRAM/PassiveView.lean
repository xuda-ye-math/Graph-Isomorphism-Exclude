module

public import Isomorphism.LogSquared.FrameRAM.CoverExit
public import GIReduce.LogSquared.Positions.TreeDualPassiveOutput
public import GIReduce.LogSquared.Positions.TreePassiveRoundOriginRun

@[expose] public section

/-! # Retain the actual residual subgroup and discard only zero-width factors -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open DualAxis GI.LogSquared.Positions
variable {v : Node} {r W u : ℕ}

structure PassiveView (v : Node) (r W : ℕ) where
  Z : Type
  [base : Fintype Z]
  [eqZ : DecidableEq Z]
  O : Type
  [slots : Fintype O]
  B : O → PassiveFactor v.p r
  [support : Fintype (Supported B)]
  action : PassiveData v.H Z B
  pos : 0 < r
  width : (∑ i, passiveWidth (B i)) ≤ W

attribute [instance] PassiveView.base PassiveView.eqZ PassiveView.slots PassiveView.support

def Profile.Record.view (a : Profile.Record v.profile r W u) (hr : 0 < r)
    (h : Function.Injective v.passiveMap) : PassiveView v r W where
  Z := a.Z
  eqZ := Classical.typeDecidableEq _
  O := a.O
  B := a.B
  support := Fintype.ofFinite _
  action := restrictPassive a.action v.passiveMap.rangeRestrict
    (fun _ _ e => h (congrArg Subtype.val e))
  pos := hr
  width := (Nat.le_add_right _ _).trans a.width

namespace PassiveView
variable (a : PassiveView v r W)

abbrev family := terminalFamily a.B a.pos a.width

def job : Cyclic v.Z (Full a.family.T a.Z) v.v.d v.v.Output where
  H := v.H
  incl := terminalInput a.action a.pos a.width
  injective := terminal_faithful _ _ _
  seeds := v.v.q.seeds
  F := v.F
  V := v.V
  C := v.C
  task := v.v.q.task
  x := v.left
  y := v.right
  size := v.v.q.size
  restore := v.v.q.restore

theorem solvable : Group.IsSolvable (perm a.job.incl).toPerm.range :=
  terminal_base_solvable _ _ _

theorem bound : a.family.widthSum ≤ W :=
  (terminal_width a.B a.pos a.width).le.trans a.width

theorem same : mixedSet a.job.task.action a.job.C a.job.x a.job.y = v.solutions := rfl

end PassiveView

end Node

end GI.LogSquared.FrameRAM
end
