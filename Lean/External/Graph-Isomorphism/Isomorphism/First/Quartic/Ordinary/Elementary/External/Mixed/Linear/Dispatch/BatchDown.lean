module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.BatchRead
public import GIMachine.Quartic.Solvable.Evaluate.Result
public import GIMachine.Quartic.Affine.Nonprincipal.Shorten
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Restrict

@[expose] public section

/-!
# Issuing a batch child or completing the merge

The child input uses the transversal entry at the current cursor.
Once the cursor reaches the end, translating the ordered answers
and shortening the merge gives the parent reply.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow.Batch

open Solvable
open Solvable.Control (tag done narrowHeader accepts prepend short result gather)

open Formula Derivation

variable {α : Type} {Γ : Context α} {t : α → Task}

theorem Visible.issue (v : Visible Γ t) (h : ∀ a, (t a).live) :
    Word Γ (fun a => (t a).rule.command) := by
  let w := fun a => (t a).item (h a)
  have hw : Scan.Table Γ (fun a => (t a).X.act (w a)) :=
    Atom.Probe.get (l := fun a => (t a).ws) (f := fun a => (t a).X.act)
      v.roster v.job.toData.degree (i := fun a => ⟨(t a).i,h a⟩) v.cursor
  have child := v.job.restrict (fun a => (t a).s) v.subgroup w hw
  apply ((Word.bit Γ true).append (v.header.append child.packet)).congr
  intro a
  rw [Rule.command,(t a).more (h a)]
  rfl

theorem Visible.complete (v : Visible Γ t) (h : ∀ a, ¬ (t a).live) :
    Word Γ (fun a => (t a).rule.output) := by
  let F := fun a => (t a).X.toFrame
  let s := fun a => (t a).s
  let ws := fun a => (t a).ws
  let z := fun a => (t a).z
  have all : Word Γ (fun a => Branch.batch (F a) (s a) (ws a) (z a)) := by
    apply v.answers.congr
    intro a
    rw [List.take_of_length_le (Nat.le_of_not_gt (h a))]
  have merge := Branch.gather (F := F) (s := s) (ws := ws) z v.job.toData.degree v.roster all
  exact Affine.Nonprincipal.shorten (fun a => (F a).view)
    (fun a => GeneratorCoset.merge
      ((ws a).map (Branch.lifted (F a) (s a) (z a)))) v.job.toData.degree merge

theorem Visible.finish (v : Visible Γ t) (h : ∀ a, ¬ (t a).live) :
    Word Γ (fun a => (t a).rule.command) := by
  apply ((Word.bit Γ false).append (v.complete h)).congr
  intro a
  rw [Rule.command,(t a).last (h a)]
  rfl

theorem down (t : α → Task) (hw : Word Γ (fun a => (t a).rule.input)) :
    Word Γ (fun a => (t a).rule.command) := by
  refine Image.cases_word (read t hw).test ?_ ?_
  · let e := @Subtype.val α (fun a => (t a).live)
    exact (read (fun a => t (e a)) (hw.reindex e)).issue (fun a => a.property)
  · let e := @Subtype.val α (fun a => ¬ (t a).live)
    exact (read (fun a => t (e a)) (hw.reindex e)).finish (fun a => a.property)

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow.Batch


