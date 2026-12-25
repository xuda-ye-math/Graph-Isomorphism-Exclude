module

public import Isomorphism.SingleExponential.Auxiliary.Launch
public import Isomorphism.SingleExponential.Auxiliary.Client

@[expose] public section

/-!
# A weighted cell for a supplied roster

The roster is a parameter here. This permits transporting a cell,
its service and every ordered child record together when the tracked
and computed covers agree.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Mixed

open Formula First First.Image First.Quartic.Inflation
open First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed Prime Cut
open GI.Position.Equalizer EqualizerRAM GI.RAM.ShortRead Coupling
open GI.RAM.SingleExponential.Subset


structure Panel (x : Prime.Job) (C : x.N.Cover) where
  i : C.p.Index
  j : C.p.Index
  width : x.N.X → ℕ
  order : ∀ u, Nat.card (x.N.A.locals (x.N.A.color u)) ≤ 2 ^ width u
  aux : GI.Auxiliary.Solver.{0,0} (ZMod x.B.p)
  f : ∀ q, Presentation.VectorCellReply C.p x.N.D x.N.hc C.covers x.N.x x.N.y i j q

namespace Panel

variable {x : Prime.Job} {C : x.N.Cover} (p : Panel x C)

abbrev source := C.p.atRow p.i
abbrev target := C.p.atRow p.j
abbrev cap := Presentation.auxCap p.source p.width
abbrev run := x.N.R.vectorCell C.p x.N.D x.N.hc C.covers x.B.e x.N.a x.N.b x.N.x x.N.y
  p.i p.j p.width p.order
abbrev step := x.N.R.handle C.p x.N.D x.N.hc C.covers x.B.e x.N.a x.N.b x.N.x x.N.y
  p.i p.j p.width p.order
abbrev threads := x.N.A.branches x.N.η C.p p.i p.j x.N.R.actual
abbrev output := Pullback.reply x.act (p.run.run p.f)
abbrev exchange := Exchange.atQuestion x C p.i (Stages.first (second p.f))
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
  p.aux (p.task g).input

abbrev eligible := x.N.D.batchGroup (x.N.A.batch p.source)
  (x.N.D.orbitSpan (x.N.A.complement p.source) x.N.x)

abbrev pair := p.eligible × x.N.A.retainedGroup x.N.η C.p p.i

abbrev joined : p.pair →* x.N.A.ambient :=
  Coupling.product p.eligible.subtype
    ((x.N.A.complement p.source).subtype.comp (x.N.A.projection x.N.η C.p p.i))
    (fun g v => x.N.A.batch_commute p.source ⟨g.val,g.property.1⟩ v.val)

theorem injective : Function.Injective p.joined := by
  intro a b he
  have h := x.N.A.unique p.source (v := a.2.val) (u := b.2.val)
    (m := ⟨a.1.val,a.1.property.1⟩) (n := ⟨b.1.val,b.1.property.1⟩) he
  have ha := congrArg Subtype.val h.2
  exact Prod.ext (Subtype.ext ha) (Subtype.ext h.1)

def solvePair (q : Pair p.pair) : q.Reply :=
  let := x.N.A.ambientEq
  Equalizer.solve (x.N.R.domain.restrict p.joined p.injective) x.N.R.positionsDomain q
    (x.N.A.ambient.subtype_injective.comp p.injective)

structure Correct : Prop where
  align : ∀ g, (first p.f g).answer = (p.solve g).answer
  middle : Stages.middle (second p.f) = p.solvePair
  last : Stages.last (second p.f) = x.N.ambientIntersection

end Panel

end GI.RAM.Auxiliary.SingleExponential.Mixed
