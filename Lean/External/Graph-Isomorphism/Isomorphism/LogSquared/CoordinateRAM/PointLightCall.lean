module

public import Isomorphism.LogSquared.CoordinateRAM.PointStackSetup
public import Isomorphism.LogSquared.CoordinateRAM.PointLightAmbient
public import Isomorphism.LogSquared.CoordinateRAM.PointLightDomain
public import Isomorphism.LogSquared.LightRAM.RootSolve

@[expose] public section

/-! # Bind an issued light ticket to the installed stack and retained presentation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack

structure LightCall where
  a : PointBoard
  [types : Fintype a.I]
  r : ℕ
  d : a.BranchPlan r
  u : Stored d
  w : ProductWork u
  s : Setup w
  l : Reached d
  hit : l.Hit u
  i : Ticket a.D (a.D.context u.model) u.left l.k
  hi : i ∈ hit.tickets

namespace LightCall
attribute [instance] types
variable (c : LightCall)

abbrev cut : CutRow := ⟨c.a,c.r,c.d.layout.slots,c.l.k⟩
abbrev data := c.cut.keptData c.d.layout

theorem regular : Anchored c.data.compress.domain :=
  (Anchored.regular c.a.D.lifted (c.a.D.roster c.d.layout).positions
    (c.a.D.roster c.d.layout).localList (c.a.D.roster c.d.layout).complete
    (c.a.D.roster c.d.layout).full).kept _

theorem anchor : Function.Injective c.data.compress.domain.anchor := by
  intro x y h
  exact Subtype.ext (congrArg (fun q : c.a.D.lifted.Point => q.val.1) h)

theorem ordered : c.data.compress.domain.points.map c.a.ordered.symm =
    List.finRange c.a.points.length :=
  CutRow.domain_ordered c.a c.d.layout

end LightCall

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
