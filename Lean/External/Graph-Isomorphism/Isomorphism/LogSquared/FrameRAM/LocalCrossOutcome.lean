module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossBase

@[expose] public section

/-! # Joint kernel and index charges on the displayed decompositions -/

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
variable (c : Cross)

instance leaderType : Fintype c.L := Fintype.ofFinite _
instance fields (i : c.I) : Finite (c.A.E i) := c.v.v.P.fields i

theorem faithful (x : c.v.H) (hp : c.pass x = 1) (h : ∀ i, c.actual i x = 1) : x = 1 :=
  (labeled c.v.v.P.L c.v.v.q.incl c.v.v.q.injective).detect x (congrArg Subtype.val hp)
    (fun i => congrArg Subtype.val (h i))

theorem strict : Gap c.A c.pass.ker c.v.z.t := by
  rw [pass,MonoidHom.ker_rangeRestrict]
  exact c.gap

theorem outcome : Outcome c.site c.projection c.pass c.account c.actual c.stripped c.A c.v.z.t := by
  let _ : Fintype ↥(leaders (axisAt c.site (fun i => (c.slot i).projection.comp (c.actual i)))) := c.leaderType
  exact applied c.site c.pass c.account c.actual c.stripped c.A c.main (data_small c.data.passive)
    c.faithful (fun i => (c.v.labels i).rangeRestrict_surjective) (fun i => (c.slot i).onto)
    c.strict

abbrev width := c.data.width
abbrev mass := centralMass c.site c.projection c.pass c.actual c.stripped
abbrev limit := levelLimit c.r c.width

theorem limit_pay : c.group.index * c.mass^3 ≤ c.limit :=
  Outcome.level_limit c.site c.projection c.pass c.account c.actual c.stripped c.A c.outcome
    (Nat.le_add_left _ _) c.data.kernel (Nat.sqrt_pos.mpr (Inventory.positive c.large))
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
