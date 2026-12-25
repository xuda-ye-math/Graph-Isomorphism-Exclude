module

public import Isomorphism.SingleExponential.Auxiliary.Panel

@[expose] public section

/-!
# A row of the weighted cell after roster transfer

All span requests precede the child requests. Their replies feed
the compressed alignment, including the failed case. Only the first
of the three subsequent stages contributes recursive records.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Mixed

open Formula First First.Image First.Quartic.Inflation
open First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed Prime Cut
open GI.Position.Equalizer EqualizerRAM GI.RAM.ShortRead Coupling
open GI.RAM.SingleExponential.Subset


namespace Branch

variable (r : Branch)

abbrev complete (a : r.b.x.N.D.SpanReply r.b.M r.b.U r.c.W r.z.tail) :=
  r.b.family.useSpan (B' := r.b.roll.atRow r.z.j)
    r.b.x.N.x r.b.x.N.y r.z.familyChoices r.b.x.N.η r.b.x.N.R.recover r.z.ψ
    (r.b.roll.atRow_mem r.b.i) r.b.x.N.A.ambient.subtype_injective
    (r.b.x.N.A.complement_le _) (Letters.d r.b) r.projected r.project_top
    r.b.x.B.e r.b.x.N.a r.b.x.b r.b.rs (r.b.ts r.z.j) r.b.spans r.c.spans r.z.q
    a.answer a.sound

end Branch

namespace Panel

variable {x : Prime.Job} (p : Panel x x.a.C) (h : p.Correct)

abbrev batch : Batch := ⟨x,p.i⟩

abbrev path (c : GeneratorCoset x.N.L) : Branch :=
  ⟨⟨p.batch,p.j,c⟩,p.width,p.order,p.aux⟩

abbrev service : Service p.batch := ⟨second p.f,h.middle,h.last⟩

theorem linked (c : GeneratorCoset x.N.L) :
    p.step c = link (p.path c).c.plan (p.path c).complete := rfl

include h

theorem aligned (c : GeneratorCoset x.N.L) :
    first p.f = (p.path c).c.answer := by
  funext g
  have eq : (first p.f g).answer = ((p.path c).c.answer g).answer := h.align g
  revert eq
  cases first p.f g
  cases (p.path c).c.answer g
  intro eq
  exact GI.Position.Batches.Context.SpanReply.mk.injEq .. |>.mpr eq

theorem result (c : GeneratorCoset x.N.L) :
    (p.step c).run p.f = (p.path c).result (p.service h) := by
  erw [p.linked,link_run,p.aligned h]
  rfl

omit h in
private theorem picks {A B C D : Type*} (a : List A) (b : List (B ⊕ C ⊕ D)) :
    ((a.map Sum.inl) ++ b.map Sum.inr).filterMap Stages.vectorPick =
      b.filterMap Sum.getLeft? := by
  rw [List.filterMap_append,List.filterMap_map,List.filterMap_map]
  have e : a.filterMap (Stages.vectorPick (B := B) (C := C) (D := D) ∘ Sum.inl) = [] :=
    List.filterMap_eq_nil_iff.mpr (fun _ _ => rfl)
  rw [e,List.nil_append]
  rfl

theorem requests (c : GeneratorCoset x.N.L) :
    (((p.step c).requests p.f).filterMap Stages.vectorPick).filterMap p.exchange =
      (p.path c).journal (p.service h) := by
  erw [p.linked,link_trace,p.aligned h,picks]
  rfl

abbrev trips (c : GeneratorCoset x.N.L) := (p.path c).journal (p.service h)
abbrev answer (c : GeneratorCoset x.N.L) := (p.path c).result (p.service h)

theorem records : p.journal = p.threads.flatMap (p.trips h) := by
  change (((assemble p.threads p.step).requests p.f).filterMap Stages.vectorPick).filterMap
    p.exchange = _
  erw [assemble_requests,List.filterMap_flatMap,List.filterMap_flatMap]
  exact congrArg (fun k => p.threads.flatMap k) (funext (p.requests h))

theorem merged : p.run.run p.f = GeneratorCoset.merge (p.threads.map (p.answer h)) := by
  change (assemble p.threads p.step).run p.f = _
  rw [assemble_run]
  exact congrArg GeneratorCoset.merge (List.map_congr_left fun c _ => p.result h c)

end Panel

end GI.RAM.Auxiliary.SingleExponential.Mixed
