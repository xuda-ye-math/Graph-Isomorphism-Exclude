module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossJointRead
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutComparison
public import Isomorphism.LogSquared.FrameRAM.CascadeDualCoverSolve
public import Isomorphism.LogSquared.FrameRAM.SummandAssemblySceneAccess

@[expose] public section

/-! # Translate a comparison into the common product over one gate representative -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open DualAxis GI.Service GI.LogSquared.Wide.Wire
open FrameTree FrameTree.Levels
namespace Cross
open ListedPair.Strata.Layout Cascade Cascade.Dual GI.Position.Batches.Mixed
variable (c : Cross) (d : c.Split) (fit : c.W ≤ 2^c.r*c.r)

abbrev via := (c.junction d fit).old
abbrev prior (g : (c.junction d fit).joint) : c.v.H := (c.via d fit g).val

def origin (t : c.v.H) : Comparison where
  a := c.junction d fit
  m := c.v.v.d
  j := {
    H := (c.junction d fit).joint
    incl := MonoidHom.id _
    injective := Function.injective_id
    seeds := (c.junction d fit).basis
    F := c.v.F
    base := c.v.v.q.base
    V := c.v.V
    C := c.v.C
    task := c.v.v.q.task.pullback (c.group.subtype.comp (c.via d fit))
    x := c.v.left
    y := (c.v.v.q.task.move t 1).symm c.v.right
    size := c.v.v.q.size
    restore := fun _ => () }
  bases := ⟨c.v.B.e,c.v.B.m,c.v.B.n,c.v.B.field,c.v.B.coeff,c.v.B.space⟩

theorem original (t : c.v.H) :
    (c.origin d fit t).node.solutions =
      c.via d fit ⁻¹' Response.shifted c.group c.v.solutions t := by
  apply Set.ext
  intro g
  exact (Batch.shifted c.v.v.q.task c.v.left c.v.right t 1 (c.prior d fit g)).symm
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
