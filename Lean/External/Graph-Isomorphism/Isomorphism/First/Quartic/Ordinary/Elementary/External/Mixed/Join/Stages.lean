module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Child.Responses
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Budget.Run

@[expose] public section

/-!
# The three stages after a successful alignment

The saved recursive replies use exactly the task list, with its order
and repetitions. Both remaining types of questions are ordinary
intersections. Their dispatch therefore ignores the default reply
on inadmissible recursive requests.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut.Join

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover
open GI.Position GI.Faithful GI.RAM.ShortRead

open GI.Position.Batches.Coupling

variable (c : Batch)

abbrev Child := c.x.N.A.retainedGroup c.x.N.η c.roll c.i
abbrev item := Option (GeneratorCoset (Child c))
abbrev reader := c.x.childAct c.i
abbrev projected := c.x.N.projectedIntersection c.x.a.C c.i
abbrev input := c.x.N.ambientIntersection

variable (z : Hit)

abbrev gather := z.b.E.gatherOver z.b.trimMap z.b.x.B.t z.b.listed z.b.gs
  z.b.source z.target rfl (z.b.family.commutes z.b.I (z.b.roll.atRow_mem z.b.i)) z.z.ψ

abbrev data := (gather z).run (Stages.first z.service)

theorem archive :
    (data z).data = z.b.taskList.map fun q => (q,z.answer q) :=
  Query.gather_run _ _ _ _

abbrev select (g : z.b.eligible) (r : z.b.rowType) :=
  z.b.E.selectRow z.b.trimMap z.b.x.B.t z.b.listed z.b.gs
    z.b.source z.target rfl (z.b.family.commutes z.b.I (z.b.roll.atRow_mem z.b.i)) z.z.ψ
    (data z) g r

theorem short (g : z.b.eligible) (r : z.b.rowType) :
    BudgetTest.Short (select z g r) :=
  z.b.E.selectRow_short z.b.trimMap z.b.x.B.t z.b.listed z.b.gs
    z.b.source z.target rfl (z.b.family.commutes z.b.I (z.b.roll.atRow_mem z.b.i)) z.z.ψ
    (data z) g r

abbrev middleRun (a : z.b.E.ArchiveOver z.b.trimMap z.b.x.B.t z.b.listed z.b.gs
    z.b.source z.target rfl (z.b.family.commutes z.b.I (z.b.roll.atRow_mem z.b.i)) z.z.ψ) :=
  placeAll z.b.eligible.subtype (z.b.family.combined z.z.ψ) z.offset z.b.gs
    (z.b.E.intersectRows z.b.trimMap z.b.x.B.t z.b.listed z.b.gs
      z.b.source z.target rfl (z.b.family.commutes z.b.I (z.b.roll.atRow_mem z.b.i)) z.z.ψ a)

abbrev solve (g : z.b.eligible) := Coupling.intersect (z.b.rowList.map (select z g))

abbrev found (g : z.b.eligible) := (solve z g).run (projected z.b)
abbrev basis (g : z.b.eligible) := g.val * z.offset
abbrev place := z.b.family.combined z.z.ψ
abbrev occupants (g : z.b.eligible) := Coupling.placed (place z) (basis z g) (found z g)
abbrev candidates := z.b.gs.flatMap (occupants z)
abbrev combine := Coupling.join z.b.x.N.η z.b.x.N.R.recover z.z.q (candidates z)

theorem middle (q : Coupling.Pair (Child z.b)) : Stages.middle z.service q = projected z.b q :=
  congrArg ULift.down
    (extend_eq z.b.roll z.b.x.N.D z.b.x.N.hc z.b.x.a.C.covers z.b.x.N.x z.b.x.a.ordinary
      ⟨.inl ⟨z.b.i,.inr (.inl q)⟩,trivial⟩).symm

theorem last (q : Coupling.Pair z.b.x.N.A.ambient) : Stages.last z.service q = input z.b q :=
  congrArg ULift.down
    (extend_eq z.b.roll z.b.x.N.D z.b.x.N.hc z.b.x.a.C.covers z.b.x.N.x z.b.x.a.ordinary
      ⟨.inl ⟨z.b.i,.inr (.inr q)⟩,trivial⟩).symm

theorem result : z.ordinary.run z.service = (combine z).run (input z.b) := by
  let finish := Coupling.join z.b.x.N.η z.b.x.N.R.recover z.z.q
  have base := Stages.chain_run z.service (gather z) (middleRun z) finish
  have placed : (middleRun z (data z)).run (projected z.b) = candidates z :=
    placeAll_run z.b.eligible.subtype (place z) z.offset z.b.gs (solve z) (projected z.b)
  have mid := (congrArg (middleRun z (data z)).run (funext (middle z))).trans placed
  exact base.trans ((congrArg (fun cs => (finish cs).run (Stages.last z.service)) mid).trans
    (congrArg (combine z).run (funext (last z))))

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut.Join
