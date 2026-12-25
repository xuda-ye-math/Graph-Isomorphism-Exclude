module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Interpreter.Cell

@[expose] public section

/-!
# Issuing and resuming a full refinement batch

The list sent to the batch machine is exactly the Cartesian product
of the two fragment lists. Flattening the row scripts preserves the
ordered occurrence list of tabulation.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic GI.RAM.First.Quartic.LabelStack
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label

namespace Refining

open GI.RAM.First.Quartic.Restriction (responses responses_tabulate cell_jobs refine_resume)

local instance equal (p : Problem) : DecidableEq p.H := p.base.injective.decidableEq

variable {p : Problem} (z : Refining p)

def replies := responses p.base (z.L.fragments z.e.reps) (z.B.fragments z.e.reps)
  (z.table.run p.x.f)

abbrev raw (j : z.Entry) := (z.command j).requests p.x.f
abbrev script (j : z.Entry) := p.x.visible (z.command j)
abbrev result (j : z.Entry) := wire p ((z.command j).run p.x.f)

theorem log : z.table.requests p.x.f = z.positions.flatMap z.raw := by
  rw [table,tabulate,Query.requests_bind,Query.requests,List.append_nil,Collect.requests]

theorem visible : p.x.visible z.table = z.positions.flatMap z.script := by
  rw [Session.visible,log,List.flatMap_assoc]

theorem output : z.replies = frames z.result z.positions :=
  responses_tabulate p.base _ _ p.x.f z.job

section

variable {α : Type} {Γ : Context α} {v : α → Problem}
    {f : ∀ i, Refining (v i)}

theorem batch (k : Access Γ v) (port : Live Γ v)
    (active : ∀ i q, q ∈ (f i).table.requests (v i).x.f → (v i).active q)
    (h : Word Γ (fun i => (f i).localInput)) :
    Plays Γ (fun i => (v i).x.visible (f i).table) (fun i => (f i).replies) := by
  have data := cell_jobs (R := fun i => (v i).base) (e := fun i => (f i).e)
    (L := fun i => (f i).L) (B := fun i => (f i).B) (c := fun i => (f i).c)
    (ambient := fun i => header (v i)) (writePair k.size.put h)
  apply Plays.congr (l := fun i => (f i).positions.flatMap (f i).script)
    (u := fun i => frames (f i).result (f i).positions) _
    (fun i => (f i).visible.symm) (fun i => (f i).output.symm)
  apply Frames.plays (x := fun i => (f i).ask) (jobs := fun i => (f i).positions)
    (l := fun i => (f i).script) (y := fun i => (f i).result) data
  intro β Δ e inc j hj read
  apply cell (k.weaken inc) (fun i => f (e i)) j (port.weaken inc) _ read
  intro i q hq
  apply active (e i) q
  rw [log]
  exact List.mem_flatMap.mpr ⟨j i,hj i,hq⟩

end

namespace Selected

theorem ready : Ready first := by
  apply ready_rule
  intro α Γ p k port f t active h ht
  obtain ⟨head,temp,localData⟩ := decode (f := fun i => (f i).z) k h
  have run := batch (f := fun i => (f i).z) k port active localData
  apply run.finish
  intro β e out
  let g := fun i => f (e i)
  have jobs := refine_resume (R := fun i => (p (e i)).base) (e := fun i => (g i).z.e)
    (L := fun i => (g i).z.L) (B := fun i => (g i).z.B) (c := fun i => (g i).z.c)
    (u := fun i => (g i).head) (tail := fun i => (g i).tail)
    (c' := fun i => (g i).z.table.run (p (e i)).x.f) (fun i => (g i).source_eq)
    (writePair (localData.reindex e) out)
  exact Stack.begin_word
    (queued ((Word.bit _ true).append (head.reindex e)) (temp.reindex e) (Word.const _ []) jobs)
    (ht.reindex e)

end Selected

theorem ready : Ready enter := by
  intro α Γ p k port x a l t step active h ht
  choose f eq good using step
  have both : Ready (fun p => LabelStack.branch (empty p) (Selected.first p)) := by
    apply Ready.choose
    · exact @ready_empty
    exact @Selected.ready
  exact both p k port _ a l t good active (expose (f := f) k (h.congr eq)) ht

end Refining

end GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

