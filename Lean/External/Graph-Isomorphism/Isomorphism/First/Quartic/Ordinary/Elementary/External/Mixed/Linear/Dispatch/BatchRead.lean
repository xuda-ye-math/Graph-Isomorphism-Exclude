module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.BatchRule
public import GIMachine.First.Labels.Transform

@[expose] public section

/-!
# Reading a batch command

The first four fields delimit the parent, the subgroup, the
transversal and the child header. A unary cursor precedes the
ordered prefix of completed replies.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow.Batch

open Solvable
open Solvable.Control (tag done narrowHeader accepts prepend short result gather)

open Formula Derivation GI.RAM.Quartic.Aligned.Common

namespace Task

variable (t : Task)

def live := t.i < t.ws.length

def item (h : t.live) := t.ws.get ⟨t.i,h⟩

def response (h : t.live) := reply (t.X.toFrame.restrict t.s).act (t.z (t.item h))

def link (h : t.live) : Link :=
  ⟨t.header ++ (t.X.restrict t.s (t.item h)).packet,t.response h,
    scan t.X t.s t.ws t.header t.z (t.i+1)⟩

theorem more (h : t.live) : t.rule.call = some (t.link h) := by
  dsimp only [Task.rule,Batch.rule]
  rw [dite_eq_left (show t.i < t.ws.length from h)]
  rfl

theorem last (h : ¬t.live) : t.rule.call = none := by
  dsimp only [Task.rule,Batch.rule]
  rw [dite_eq_right (show ¬t.i < t.ws.length from h)]

theorem next {l : Link} (e : t.rule.call = some l) : t.live := by
  by_contra h
  rw [t.last h] at e
  contradiction

end Task

variable {α : Type} {Γ : Context α}

structure Visible (Γ : Context α) (t : α → Task) : Prop where
  job : Input Γ (fun a => (t a).X)
  subgroup : Selection.Gens Γ (fun a => (t a).X.toFrame) (fun a => (t a).s)
  roster : Selection.Gens Γ (fun a => (t a).X.toFrame) (fun a => (t a).ws)
  header : Word Γ (fun a => (t a).header)
  cursor : Num Γ (fun a => (t a).i)
  answers : Word Γ (fun a => Branch.batch (t a).X.toFrame (t a).s
    ((t a).ws.take (t a).i) (t a).z)

theorem read (t : α → Task) (h : Word Γ (fun a => (t a).rule.input)) : Visible Γ t := by
  dsimp only [Task.rule,rule,batch] at h
  obtain ⟨x,h⟩ := Fields.split h
  obtain ⟨s,h⟩ := Fields.split h
  obtain ⟨ws,h⟩ := Fields.split h
  obtain ⟨header,h⟩ := Fields.split h
  obtain ⟨i,answers⟩ := Labels.readNat h
  exact ⟨Input.read x,s,ws,header,i,answers⟩

theorem Visible.test {t : α → Task} (v : Visible Γ t) :
    Num Γ (fun a => Image.bit (t a).live) := by
  apply (v.cursor.iteLt v.roster.count (Num.const Γ 1) (Num.const Γ 0)).congr
  intro a
  split
  · exact (Image.bit_true ‹_›).symm
  · exact (Image.bit_false ‹_›).symm

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow.Batch


