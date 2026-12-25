module

public import GIReduce.Position.Batches.PrimeSingleton
public import Isomorphism.SingleExponential.Auxiliary.Alignment

@[expose] public section

/-!
# The successful branch

A success determines both the generators of the eligible subgroup and
an aligned target. The alignment unit is recovered against the original
two spans at the compressed representative times its ambient offset.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Mixed

open Formula First First.Image GI.Faithful
open First.Quartic.Inflation First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Batches GI.Position.Equalizer GI.Position.Batches.Mixed

structure Branch where
  z : Cut.Route
  width : z.b.x.N.X → ℕ
  order : ∀ i, Nat.card (z.b.x.N.A.locals (z.b.x.N.A.color i)) ≤ 2 ^ width i
  aux : GI.Auxiliary.Solver.{0,0} (ZMod z.b.x.B.p)

namespace Branch

variable (r : Branch)

abbrev b := r.z.b
abbrev c : Comparison := ⟨r.b,r.z.j,r.z.tail,r.width,r.order,r.aux⟩
abbrev aim := r.c.reply.answer
abbrev projected := r.b.x.N.A.projectedGenerators r.b.x.N.η r.b.roll r.b.i
  r.b.x.N.R.actual r.b.x.N.R.actual_top
abbrev project_top := r.b.x.N.A.projectedGenerators_top r.b.x.N.η r.b.roll r.b.i
  r.b.x.N.R.actual r.b.x.N.R.actual_top
abbrev follow := r.b.family.useSpan (B' := r.b.roll.atRow r.z.j)
  r.b.x.N.x r.b.x.N.y r.z.familyChoices r.b.x.N.η r.b.x.N.R.recover r.z.ψ
  (r.b.roll.atRow_mem r.b.i) r.b.x.N.A.ambient.subtype_injective
  (r.b.x.N.A.complement_le _) (Letters.d r.b) r.projected r.project_top
  r.b.x.B.e r.b.x.N.a r.b.x.b r.b.rs (r.b.ts r.z.j) r.b.spans r.c.spans r.z.q
  r.aim r.c.reply.sound

theorem reject (h : r.aim = none) : r.follow = .done none := by
  unfold follow
  unfold Family.useSpan
  split
  · rfl
  · rename_i hg _
    cases h.symm.trans hg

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

abbrev unit := w.b.x.N.D.alignUnit w.b.M w.z.tail w.a w.b.x.B.e w.b.x.N.a w.b.x.b
  w.b.rs (w.b.ts w.z.j)
abbrev aligned := w.b.x.N.D.alignUnit_correct _ _ _ _ w.a w.sound w.b.x.B.e w.b.x.N.a
  w.b.x.b w.b.rs (w.b.ts w.z.j) w.b.spans w.r.c.spans
abbrev target := w.b.family.goal w.b.x.N.x w.b.x.N.y w.b.x.N.η w.z.q w.m w.aligned

theorem moves : w.b.x.N.D.move w.offset w.unit w.target.val = w.b.x.N.y :=
  alignedTarget_apply w.aligned _

theorem unit_test : Span.adjust w.b.x w.b.rs (w.b.ts w.z.j) w.offset = some w.unit := by
  have h := w.b.x.N.D.rep_aligns _ _ _ _ w.a w.sound
  rw [← w.b.spans,← w.r.c.spans,← w.b.x.N.D.correction_iff w.b.x.B.e w.b.x.N.a w.b.x.b] at h
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp h
  unfold Span.adjust unit GI.Position.Batches.Context.alignUnit
  rw [GI.Position.Batches.Context.primeCorrection_one,hu]
  rfl

abbrev vector := w.b.family.vector w.b.x.N.x w.z.familyChoices w.b.x.N.η w.b.x.N.R.recover
  w.z.ψ (w.b.roll.atRow_mem w.b.i) w.b.x.N.A.ambient.subtype_injective
  (w.b.x.N.A.complement_le _) (Letters.d w.b) w.gs w.r.projected w.top w.r.project_top
  w.z.q w.m w.target

theorem program : w.r.follow = w.vector := by
  unfold Branch.follow Family.useSpan
  split
  · rename_i h _
    cases h.symm.trans w.hit
  · rename_i g _ hg _
    have : g = w.a := Option.some.inj (hg.symm.trans w.hit)
    subst g
    rfl

end Win
end GI.RAM.Auxiliary.SingleExponential.Mixed
