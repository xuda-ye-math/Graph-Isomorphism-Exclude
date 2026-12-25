module

public import Isomorphism.SingleExponential.Auxiliary.Triple
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Join.Translate
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Join.Recover
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Cosets

@[expose] public section

/-!
# Restoring the original coupling

The triple solver contributes at most one coset. Project it into
the ambient group, translate it by the successful alignment, intersect
there and lift every returned permutation back to the original action.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Mixed

open Formula First First.Image First.Quartic.Inflation
open First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed Prime Cut
open GI.Position.Equalizer EqualizerRAM GI.RAM.ShortRead Coupling
open GI.RAM.SingleExponential.Subset


namespace Sheet

variable (s : Sheet)

abbrev Candidate := GeneratorCoset s.b.x.N.A.ambient

abbrev candidates := placed (Pairing.joined s.b) s.w.offset s.solved

abbrev keep (c : s.Candidate) := Coupling.pull s.b.x.N.R.recover
  (s.b.x.N.ambientIntersection (Coupling.issue s.b.x.N.η s.w.z.q c)).answer

abbrev combine := Coupling.join s.b.x.N.η s.b.x.N.R.recover s.w.z.q s.candidates
abbrev output := s.combine.run s.b.x.N.ambientIntersection

theorem merged : s.output = GeneratorCoset.merge (s.candidates.map s.keep) := by
  rw [output,combine,Coupling.join,Query.run_bind,Query.collectAt_run,Query.run,List.map_map]
  rfl

end Sheet

namespace Filled

variable {α : Type} {Γ : Formula.Context α} {s : α → Sheet} (h : Filled Γ s)
include h

theorem placed : Archive.Visible Γ (fun i => Pullback.coset (s i).b.x.amb)
    (fun i => (s i).candidates) :=
  Cut.Join.placedWord (fun i => Pairing.joined (s i).b) (fun i => (s i).b.x.amb)
    (fun i => (s i).w.offset) (fun i => (s i).solved) h.ready.surface.visible.total
    h.solved (Ready.translation h.ready)

theorem keep (c : ∀ i, (s i).Candidate)
    (w : Word Γ (fun i => Pullback.coset (s i).b.x.amb (c i))) :
    Word Γ (fun i => Pullback.reply (s i).b.x.act ((s i).keep (c i))) := by
  have left := h.ready.coset.congr (fun i =>
    Cut.Join.issueWord (s i).b.x.amb (s i).b.x.N.η (s i).w.z.q)
  have both := EqualizerRAM.ambientIntersection (fun i => (s i).b.x.N)
    (fun i => (s i).b.x.B.v) h.ready.surface.visible.exposed
    (fun i => Coupling.issue (s i).b.x.N.η (s i).w.z.q (c i)) left w
  exact both.congr fun i => Cut.Join.recoverWord (s i).b.x.amb (s i).b.x.N.η (s i).b.x.N.R.recover
    (s i).w.z.q (s i).b.x.N.R.recover_left (s i).b.x.N.ambientIntersection (c i)

theorem output : Word Γ (fun i => Pullback.reply (s i).b.x.act (s i).output) := by
  let n := fun i => (s i).candidates.length
  have outer : Outer.Input Γ (fun i => (s i).b.x.a) :=
    ⟨h.ready.surface.visible.display,h.ready.surface.visible.exposed⟩
  have m := @Archive.Visible.count α Γ (fun i => (s i).Candidate)
    (fun i => Pullback.coset (s i).b.x.amb) (fun i => (s i).candidates) h.placed
  have cs := @Archive.Visible.entries α Γ (fun i => (s i).Candidate)
    (fun i => Pullback.coset (s i).b.x.amb) (fun i => (s i).candidates) h.placed
  have ret := (h.liftFin n).keep (fun z => (s z.1).candidates.get z.2) cs
  have all := outer.collect (X := fun i => (s i).Candidate)
    (fun i => (s i).candidates) (fun i => (s i).keep) m ret
  exact Word.congr all fun i => congrArg (Pullback.reply (s i).b.x.act) (s i).merged.symm

end Filled
end GI.RAM.Auxiliary.SingleExponential.Mixed
