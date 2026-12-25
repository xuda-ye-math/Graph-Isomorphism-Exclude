module

public import Isomorphism.LogSquared.LightRAM.Convert
public import Isomorphism.LogSquared.LightRAM.Branches
public import Isomorphism.LogSquared.LightRAM.Letters

@[expose] public section

/-! # The eligible coset and the correction at its translated representative -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula First First.Image GI.Faithful
open First.Quartic.Inflation First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Batches GI.Position.Equalizer GI.Position.Batches.Mixed

structure Route where
  b : RowCut
  j : b.x.Index
  q : GeneratorCoset b.x.N.L

namespace Route

variable (z : Route)

abbrev tail := z.b.x.N.η z.q.rep
abbrev familyChoices := z.b.x.N.R.corrections z.b.x.N.D z.b.x.B.e
  z.b.x.N.a z.b.x.N.b z.b.x.N.x

abbrev ψ := z.b.x.N.A.projection z.b.x.N.η z.b.roll z.b.i
abbrev xs := z.b.x.N.R.listed z.b.I
abbrev reply := z.b.family.OrdinaryReply z.b.x.N.x z.ψ

abbrev targetSpan := (z.b.x.N.R.cyclic_spec (z.b.roll.atRow z.j) z.b.x.N.D z.b.x.N.b
  z.b.x.N.y).2.2

end Route

structure Branch where
  z : Route
  width : z.b.x.N.X → ℕ
  order : ∀ i, Nat.card (z.b.x.N.A.locals (z.b.x.N.A.color i)) ≤ 2 ^ width i
  aux : GI.Auxiliary.Solver.{0,0} z.b.x.B.F

namespace Branch

variable (r : Branch)

abbrev b := r.z.b
abbrev c : Comparison := ⟨r.b,r.z.j,r.z.tail,r.width,r.order,r.aux⟩
abbrev aim := r.c.reply.answer
abbrev projected := r.b.x.N.A.projectedGenerators r.b.x.N.η r.b.roll r.b.i
  r.b.x.N.R.actual r.b.x.N.R.actual_top
abbrev project_top := r.b.x.N.A.projectedGenerators_top r.b.x.N.η r.b.roll r.b.i
  r.b.x.N.R.actual r.b.x.N.R.actual_top
abbrev Accept (v : Option (GeneratorCoset r.b.M)) :=
  GI.FiniteAlgebra.Transport.answers v =
    r.b.x.N.D.alignSet r.b.M r.b.U r.c.W r.z.tail

abbrev byAnswer (v : Subtype r.Accept) := r.b.family.useSpan (B' := r.b.roll.atRow r.z.j)
  r.b.x.N.x r.b.x.N.y r.z.familyChoices r.b.x.N.η r.b.x.N.R.recover r.z.ψ
  (r.b.roll.atRow_mem r.b.i) r.b.x.N.A.ambient.subtype_injective
  (r.b.x.N.A.complement_le _) (Letters.d r.b) r.projected r.project_top
  r.b.x.B.e r.b.x.N.a r.b.x.N.b r.b.rs (r.b.ts r.z.j) r.b.spans r.c.spans r.z.q
  v.val v.property

abbrev follow := r.byAnswer ⟨r.aim,r.c.reply.sound⟩

private theorem transport {T Y : Type} {P : T → Prop} (f : Subtype P → Y)
    {x y : T} (hx : P x) (hy : P y) (h : x = y) : f ⟨x,hx⟩ = f ⟨y,hy⟩ :=
  congrArg f (Subtype.ext h)

theorem rewriteAnswer (v : Option (GeneratorCoset r.b.M)) (h : r.aim = v) :
    r.follow = r.byAnswer ⟨v,Eq.mp (congrArg r.Accept h) r.c.reply.sound⟩ :=
  transport r.byAnswer r.c.reply.sound _ h

theorem reject (h : r.aim = none) : r.follow = .done none := by
  rw [r.rewriteAnswer none h]
  rfl

end Branch

structure Win where
  r : Branch
  a : GeneratorCoset r.b.M
  hit : r.aim = some a

namespace Win

variable (w : Win)

abbrev b := w.r.b
abbrev z := w.r.z
abbrev m := w.a.rep
abbrev offset := w.m.val * w.z.tail

theorem sound : w.a.solutions = w.b.x.N.D.alignSet w.b.M w.b.U w.r.c.W w.z.tail := by
  have ha := w.r.c.reply.sound
  rw [show w.r.c.reply.answer = some w.a from w.hit] at ha
  exact ha

abbrev gs := w.b.x.N.D.eligibleGens w.b.M w.b.U w.r.c.W w.z.tail w.a w.sound
theorem top : listGroup w.gs = ⊤ := w.b.x.N.D.eligibleGens_top _ _ _ _ _ w.sound

theorem generators : w.gs.map w.b.perm = w.a.generators.map w.b.f := by
  have h := congrArg (fun l => l.map w.b.x.amb)
    (GI.Position.Batches.internal_map (w.a.generators.map w.b.M.subtype))
  rw [List.map_map,List.map_map] at h
  rw [gs,GI.Position.Batches.Context.eligibleGens,List.map_map]
  exact h

abbrev unit := w.b.x.N.D.alignUnit w.b.M w.z.tail w.a w.b.x.B.e w.b.x.N.a w.b.x.N.b
  w.b.rs (w.b.ts w.z.j)
abbrev aligned := w.b.x.N.D.alignUnit_correct _ _ _ _ w.a w.sound w.b.x.B.e w.b.x.N.a
  w.b.x.N.b w.b.rs (w.b.ts w.z.j) w.b.spans w.r.c.spans
abbrev target := w.b.family.goal w.b.x.N.x w.b.x.N.y w.b.x.N.η w.z.q w.m w.aligned

theorem moves : w.b.x.N.D.move w.offset w.unit w.target.val = w.b.x.N.y :=
  alignedTarget_apply w.aligned _

theorem unit_test : w.b.x.N.D.primeCorrection w.b.x.B.e w.b.x.N.a w.b.x.N.b
    w.b.rs (w.b.ts w.z.j) w.offset = some w.unit := by
  have h := w.b.x.N.D.rep_aligns _ _ _ _ w.a w.sound
  rw [← w.b.spans,← w.r.c.spans,← w.b.x.N.D.primeCorrection_iff w.b.x.B.e w.b.x.N.a w.b.x.N.b] at h
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp h
  unfold unit GI.Position.Batches.Context.alignUnit
  rw [hu]
  rfl

abbrev vector := w.b.family.vector w.b.x.N.x w.z.familyChoices w.b.x.N.η w.b.x.N.R.recover
  w.z.ψ (w.b.roll.atRow_mem w.b.i) w.b.x.N.A.ambient.subtype_injective
  (w.b.x.N.A.complement_le _) (Letters.d w.b) w.gs w.r.projected w.top w.r.project_top
  w.z.q w.m w.target

theorem program : w.r.follow = w.vector := by
  rw [w.r.rewriteAnswer _ w.hit]
  rfl

end Win

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
