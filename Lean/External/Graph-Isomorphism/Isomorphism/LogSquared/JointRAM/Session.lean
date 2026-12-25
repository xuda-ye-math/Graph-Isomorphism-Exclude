module

public import Isomorphism.LogSquared.JointRAM.Project

@[expose] public section

/-! # Routing the labelled worker's script through the original split frame -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.JointPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.TablesRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.FactorPlay
open GI.Quartic.TableRAM.Primitive (Parsed parse)
open GI.Quartic.TableRAM.Primitive

open GI.Quartic.TableRAM (Session)
open GI.RAM.ShortRead
namespace Task
variable (z : Task) (r : Rates)

theorem room : z.labels.extra.degree ≤ Labels.allowance z.x.X.d z.x.X.N :=
  Labels.points (z.c.factor z.p z.y) z.p.hd z.active z.narrow

abbrev relay := Labels.relay z.x.h z.labels.extra z.room r z.labels.localInput z.x.fee

abbrev session : Session where
  d := z.x.X.d
  s := z.x.s + z.labels.n
  G := z.x.G × z.labels.extra.group
  R := addAuxiliary z.x.R z.labels.extra
  t := z.labels.localInput
  r := Joint.internal r
  f := Labels.replies z.x.h z.labels.extra z.room r z.labels.localInput z.x.fee z.x.X.f
  script := fun q => z.x.X.log (z.relay r q)

abbrev worker := z.labels.inner z.D r ((by decide : 1 ≤ 5).trans z.p.hd) z.cells

abbrev reported := Work.marked z.p z.y r z.active z.narrow z.c

abbrev limit := Cascade.allowance z.x ^ Joint.exponent

theorem area (hn : z.y.n ≤ Cascade.allowance z.x ^ 4) :
    Label.allowance z.labels.m z.labels.width ≤ z.limit :=
  Labels.area (z.c.factor z.p z.y) z.p.hd z.active (Cascade.minimum z.x)
    (Labels.widen z.y (Cascade.capacity z.x) z.narrow) hn

end Task

end GI.LogSquared.Wide.Wire.JointPlay
end
