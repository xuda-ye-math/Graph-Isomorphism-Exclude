module

public import Isomorphism.LogSquared.RelativeRAM.Joint.Project

@[expose] public section

/-! # Routing the labelled worker's script through the original split frame -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeJointPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.RelativeFactorPlay
open GI.Quartic.TableRAM.Primitive (Parsed parse)
open GI.Quartic.TableRAM.Primitive

open GI.Quartic.TableRAM (Session)
open GI.RAM.ShortRead
namespace Task
variable (z : Task) (r : Rates)

theorem room : z.labels.extra.degree ≤ Labels.allowance z.x.X.d z.x.X.N :=
  VisibleTable.columns z.x.D z.y z.y.fixed z.x.T.bounded (z.c.factor z.p z.y)
    z.p.hd z.x.hk z.active z.narrow

abbrev extra := z.labels.extra
abbrev enlarged := addAuxiliary z.x.R z.extra
abbrev bound := VisibleTable.extra_bound (z.c.factor z.p z.y) (z.p.hd.trans z.x.hk)
  z.active (VisibleTable.quotient z.x.D z.y z.y.fixed z.x.T.bounded)
abbrev tag := OneSided.tag z.labels z.bound
abbrev port := z.x.h.labels z.tag z.room

abbrev relay (q : (Joint.internal r).Request z.enlarged z.labels.localInput) :=
  OneSided.send z.port z.x.h.cap z.enlarged z.x.fee q.val

abbrev session : Session where
  d := z.x.k
  s := z.x.s + z.labels.n
  G := z.x.G × z.labels.extra.group
  R := addAuxiliary z.x.R z.labels.extra
  t := z.labels.localInput
  r := Joint.internal r
  f := OneSided.replies z.port z.x.h.cap z.x.fee z.x.X.f z.enlarged (Joint.internal r) z.labels.localInput
  script := fun q => z.x.X.log (z.relay r q)

abbrev worker := z.labels.inner z.D r ((by decide : 1 ≤ 5).trans (z.p.hd.trans z.x.hk)) z.cells

theorem accepted : (z.session r).valid (z.worker r) :=
  OneSided.checked z.port z.x.h.cap z.x.fee (z.worker r) z.x.X.f
    (OneSided.inner z.x.D z.y z.x.hi z.y.fixed z.x.T.bounded z.p.hd z.x.hk
      (z.c.factor z.p z.y) z.active r z.y.legal.1 z.y.legal.2)
    (fun q _ => z.x.good q)

abbrev reported := Work.marked z.p z.y r z.active z.narrow z.c

abbrev limit := RelativeCascade.allowance z.x ^ Joint.exponent

set_option maxHeartbeats 1500000 in
theorem area (hn : z.y.n ≤ RelativeCascade.allowance z.x ^ 4) :
    Label.allowance z.labels.m z.labels.width ≤ z.limit :=
  Labels.area (z.c.factor z.p z.y) (z.p.hd.trans z.x.hk) z.active (RelativeCascade.minimum z.x)
    (Labels.widen z.y.toJob (RelativeCascade.capacity z.x) z.narrow) hn

end Task

end GI.LogSquared.Wide.Wire.RelativeJointPlay
end
