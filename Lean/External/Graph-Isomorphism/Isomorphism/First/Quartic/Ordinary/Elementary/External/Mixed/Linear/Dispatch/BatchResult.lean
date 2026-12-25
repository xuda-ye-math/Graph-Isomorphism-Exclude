module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.BatchDown
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Control.Range

@[expose] public section

/-!
# Returning a reply to a batch

One complete response frame is appended after the earlier frames.
The saved parent, generator list, transversal and child header stay
unchanged. Only the cursor and the reply prefix advance.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow.Batch

open Solvable
open Solvable.Control (tag done narrowHeader accepts prepend short result gather)

open Formula Derivation GI.RAM.Quartic.Aligned.Common

theorem extend (t : Task) (h : t.live) :
    Branch.batch t.X.toFrame t.s (t.ws.take t.i) t.z ++ Driver.frame (t.response h) =
      Branch.batch t.X.toFrame t.s (t.ws.take (t.i+1)) t.z := by
  rw [List.take_succ_eq_append_getElem (show t.i < t.ws.length from h),
    Branch.batch,Branch.batch,LabelStack.frames_append]
  simp only [Task.response,Task.item,List.get_eq_getElem,LabelStack.frames,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]

variable {α : Type} {Γ : Context α} {t : α → Task}

theorem Visible.advance (v : Visible Γ t) (h : ∀ a, (t a).live)
    (hz : Word Γ (fun a => (t a).response (h a))) :
    Word Γ (fun a => ((t a).link (h a)).resume) := by
  have prefixWord := (v.answers.append (Fields.frame_word hz)).congr
    (fun a => extend (t a) (h a))
  have cursor := (v.cursor.add (Num.const Γ 1)).put.append prefixWord
  have header := (Fields.frame_word v.header).append cursor
  have roster := (Fields.frame_word v.roster).append header
  have subgroup := (Fields.frame_word v.subgroup).append roster
  exact (Num.const Γ 7).put.append ((Fields.frame_word v.job.packet).append subgroup)

theorem up (t : α → Task) (l : α → Link) (he : ∀ a, (t a).rule.call = some (l a))
    (hw : Word Γ (fun a => (t a).rule.input)) (hz : Word Γ (fun a => (l a).response)) :
    Word Γ (fun a => (l a).resume) := by
  have h := fun a => (t a).next (he a)
  have eq : ∀ a, (t a).link (h a) = l a :=
    fun a => Option.some.inj (((t a).more (h a)).symm.trans (he a))
  have answer : Word Γ (fun a => (t a).response (h a)) :=
    hz.congr (fun a => congrArg Link.response (eq a).symm)
  exact ((read t hw).advance h answer).congr fun a => congrArg Link.resume (eq a)

theorem runs : Runs accept := Solvable.Control.runs_of_range Task.rule down up

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow.Batch


