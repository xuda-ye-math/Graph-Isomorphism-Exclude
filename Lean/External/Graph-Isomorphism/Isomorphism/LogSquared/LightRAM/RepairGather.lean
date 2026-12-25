module

public import Isomorphism.LogSquared.LightRAM.RepairReply
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Restore.Translate
public import GIMachine.First.Listed.Merge.Word

@[expose] public section

/-!
# Collecting the lifted replies in transversal order

A negative reply contributes its flag to the stream, so neither the
failure pattern nor the first successful representative is supplied
to the merger.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM.Repair

open Formula Image GI.Faithful GI.RAM.ShortRead GI.RAM.Quartic
open GI.FiniteAlgebra (Coordinates)
open GI.FiniteAlgebra.Transport Module
open GI.Position GI.Position.Batches GI.Position.Equalizer
open EqualizerRAM Elimination

namespace Patch

variable (t : Patch)

abbrev translated (r : t.S) := bringBack t.ks t.T.subtype r (t.reply r)
abbrev replies := t.tails.map t.translated
abbrev merged := Batches.restore t.ks t.T t.tails t.reply
abbrev short := retain t.D.action t.ps t.merged

theorem gathered :
    Listed.Merge.raw t.x.x.width (Codec.nat.put t.replies.length ++
      t.replies.flatMap (Pullback.reply t.u)) = Pullback.reply t.u t.merged := by
  let R : Numbered t.x.x.width t.x.x.width t.S :=
    { action := t.u
      injective := t.faithful
      gens := t.s
      generated := internal_generated _
      classBound := GammaHat.of_injective t.u t.faithful (GammaHat.perm (by simp)) }
  have h := Listed.Merge.raw_eq R t.replies
  rw [Listed.Merge.stream_eq] at h
  exact h

end Patch

variable {aux : GI.RAM.Auxiliary.SingleExponential.Solver} {α β : Type} {Γ : Formula.Context α} {t : α → Patch}

namespace Data

variable (h : Data aux Γ t)
include h

variable (run : Requests aux)
include run

theorem translated (r : ∀ i, (t i).S) (hr : Scan.Table Γ (fun i => (t i).u (r i))) :
    Word Γ (fun i => Pullback.reply (t i).u ((t i).translated (r i))) :=
  RestoreRAM.translate (fun i => (t i).u) (fun i => (t i).T.subtype) (fun i => (t i).ks)
    r (fun i => (t i).reply (r i)) h.degree h.kernel hr (h.answer r hr run)

theorem merged : Word Γ (fun i => Pullback.reply (t i).u (t i).merged) := by
  let l := fun i => (t i).tails
  have n := Atom.Probe.count (l := l) (f := fun i => (t i).u) h.tails
  have hs := Atom.Probe.entries (l := l) (f := fun i => (t i).u) h.tails h.degree
  have ht := (h.liftFin (fun i => (l i).length)).translated run (fun z => (l z.1).get z.2) hs
  have all := Restrict.flatMap_word (l := l)
    (f := fun i r => Pullback.reply (t i).u ((t i).translated r)) n ht
  have stream : Word Γ (fun i => Codec.nat.put (t i).replies.length ++
      (t i).replies.flatMap (Pullback.reply (t i).u)) := by
    apply (n.put.append all).congr
    intro i
    simp only [Patch.replies,l,List.length_map,List.flatMap_map]
  exact (Listed.Merge.raw_word h.degree stream).congr fun i => (t i).gathered

theorem short : Word Γ (fun i => Pullback.reply (t i).u (t i).short) :=
  GI.RAM.QuarticProjection.Cyclic.shorten (fun i => (t i).u)
    (fun i => (t i).faithful) (fun i => Sift.fastMember (t i).D.action (t i).ps)
    (fun i => Sift.fastMember_correct _ (t i).D.injective _ (t i).D.complete)
    (fun i => (t i).merged) h.degree (h.merged run)

end Data
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM.Repair
