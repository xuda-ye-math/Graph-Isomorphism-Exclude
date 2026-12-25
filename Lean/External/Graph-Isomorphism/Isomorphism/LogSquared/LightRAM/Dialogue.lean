module

public import Isomorphism.LogSquared.LightRAM.Send

@[expose] public section

/-! # Index the three services at each cell of the weighted plan -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula First First.Image First.Quartic.Inflation
open First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed
open GI.Position.Equalizer EqualizerRAM GI.RAM.ShortRead Coupling
open GI.RAM.SingleExponential.Subset


abbrev CellReplies (x : Job) (i j : x.Index) :=
  ∀ q, Presentation.VectorCellReply x.z.p x.N.D x.N.hc x.C.covers x.N.x x.N.y i j q

set_option maxHeartbeats 900000 in
structure Dialogue (x : Job) where
  i : x.z.p.Index
  j : x.z.p.Index
  f : CellReplies x i j

namespace Dialogue

variable {x : Job} (p : Dialogue x)

abbrev width (_p : Dialogue x) := x.N.width x.A.W.e
abbrev order (_p : Dialogue x) := x.z.widths.order

abbrev source := x.z.p.atRow p.i
abbrev target := x.z.p.atRow p.j
abbrev cap := Presentation.auxCap p.source p.width
abbrev run := x.N.R.vectorCell x.z.p x.N.D x.N.hc x.C.covers x.B.e x.N.a x.N.b x.N.x x.N.y
  p.i p.j p.width p.order
abbrev step := x.N.R.handle x.z.p x.N.D x.N.hc x.C.covers x.B.e x.N.a x.N.b x.N.x x.N.y
  p.i p.j p.width p.order
abbrev threads := x.N.A.branches x.N.η x.z.p p.i p.j x.N.R.actual
abbrev output := Pullback.reply x.act (p.run.run p.f)
abbrev exchange := Exchange.atQuestion x p.i (Stages.first (second p.f))
abbrev journal := ((p.run.requests p.f).filterMap Stages.vectorPick).filterMap p.exchange

abbrev task (g : x.N.A.ambient) : Task where
  x := x
  H := x.N.A.pure p.source
  gens := x.N.R.auxiliaryGenerators p.source p.width p.order
  top := x.N.R.auxiliaryGenerators_top p.source p.width p.order
  X := p.source
  domain := x.N.R.listedDomain p.source
  action := permutation x.N.A.action p.source
  faithful := permutation_injective _ _ x.N.A.ambient.subtype_injective
  rs := x.N.R.cyclic p.source x.N.D x.N.b x.N.x
  ts := x.N.R.cyclic p.target x.N.D x.N.b x.N.y
  z := g

abbrev solve (g : x.N.A.ambient) :=
  let := x.N.A.ambientEq
  x.aux (p.task g).input

abbrev eligible := x.N.D.batchGroup (x.N.A.batch p.source)
  (x.N.D.orbitSpan (x.N.A.complement p.source) x.N.x)

abbrev pair := p.eligible × x.N.A.retainedGroup x.N.η x.z.p p.i

abbrev joined : p.pair →* x.N.A.ambient :=
  Coupling.product p.eligible.subtype
    ((x.N.A.complement p.source).subtype.comp (x.N.A.projection x.N.η x.z.p p.i))
    (fun g v => x.N.A.batch_commute p.source ⟨g.val,g.property.1⟩ v.val)

theorem injective : Function.Injective p.joined := by
  intro a b he
  have h := x.N.A.unique p.source (v := a.2.val) (u := b.2.val)
    (m := ⟨a.1.val,a.1.property.1⟩) (n := ⟨b.1.val,b.1.property.1⟩) he
  have ha := congrArg Subtype.val h.2
  exact Prod.ext (Subtype.ext ha) (Subtype.ext h.1)

def solvePair (q : Coupling.Pair p.pair) : q.Reply :=
  let := x.N.A.ambientEq
  Equalizer.solve (x.N.R.domain.restrict p.joined p.injective) x.N.R.positionsDomain q
    (x.N.A.ambient.subtype_injective.comp p.injective)

structure Correct : Prop where
  align : ∀ g, (first p.f g).answer = (p.solve g).answer
  middle : Stages.middle (second p.f) = p.solvePair
  last : Stages.last (second p.f) = x.N.ambientIntersection

end Dialogue

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
