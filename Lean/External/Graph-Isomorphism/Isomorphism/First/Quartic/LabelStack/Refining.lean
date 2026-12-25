module

public import Isomorphism.First.Quartic.LabelStack.Grouping
public import Isomorphism.First.Quartic.LabelCells.Batch
public import GIMachine.First.Quartic.Restriction.Refine

@[expose] public section

/-!
# The refinement instruction

A test on the source fragments separates the immediate answer from the
nonempty case. In the latter case the block runs the cell table once,
retains its ordered answers, and constructs the batch of target fibers.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Active.LabelStack

open GI.RAM GI.RAM.First GI.RAM.First.Labels GI.RAM.Formula
open GI.RAM.First.Quartic.LabelStack GI.RAM.First.Quartic.Restriction
open GI.Tables GI.Tables.Label

structure Refining where
  D : Domain
  I : Type
  J : Type
  [left : DecidableEq I]
  [right : DecidableEq J]
  [equal : DecidableEq D.H]
  L : Side D.H I
  B : Side D.H J
  c : Grid D.H I J
  M : Subgroup D.H
  K : Subgroup D.H
  P : Subgroup D.H
  Q : Subgroup D.H
  e : Refinement M K P Q
  [test : DecidablePred (· ∈ Q)]
  rest : Bits
  child : Bits
  small : Small D.B.p c

attribute [instance] Refining.left Refining.right Refining.equal Refining.test

namespace Refining

variable (z : Refining)

def header := pair z.D.header z.rest

def data := pair (refineData z.D.S.base z.e) z.child

def input := pair z.header (pair z.data (rect z.D.S.base z.L z.B z.c))

def localInput := refineInput z.D.S.base z.L z.B z.c z.e

def table := LabelCells.rectangle z.D z.L z.B z.c z.e

def source := (z.L.fragments z.e.reps).rows

def tagged := z.source.isEmpty :: z.input

def immediate := Jump.done (z.D.wire (if z.B.rows.isEmpty then Orbit.start z.D.S.base else none))

def empty := rule (fun z : Refining => z.D.B) input immediate (fun _ => [])

section

variable {α : Type} {Γ : Context α} {f : α → Refining}

theorem decode (h : Word Γ (fun i => (f i).input)) :
    Word Γ (fun i => (f i).D.header) ∧
    Word Γ (fun i => template (f i).header (f i).child) ∧
    Word Γ (fun i => (f i).localInput) := by
  obtain ⟨hh,hr⟩ := readPair h
  have ha := (readPair hh).1
  have hp := (LabelCells.read_header (D := fun i => (f i).D) ha).1
  obtain ⟨hd,ht⟩ := readPair hr
  obtain ⟨he,hc⟩ := readPair hd
  exact ⟨ha,template_word hh hc,hp.put.append (writePair he ht)⟩

theorem check (h : Word Γ (fun i => (f i).localInput)) :
    Num Γ (fun i => Image.bit ((f i).source = [])) ∧
    Num Γ (fun i => Image.bit ((f i).B.rows.isEmpty = true)) :=
  refine_empty (R := fun i => (f i).D.S.base) (e := fun i => (f i).e)
    (L := fun i => (f i).L) (B := fun i => (f i).B) (c := fun i => (f i).c) h

end

theorem expose : Transform input tagged := by
  intro α Γ f h
  have he := (check (f := f) (decode (f := f) h).2.2).1
  apply ((Word.iteEq he (Num.const _ 1) (Word.bit _ true) (Word.bit _ false)).append h).congr
  intro i
  simp only [Image.bit_eq,tagged]
  cases (f i).source <;> rfl

theorem effective_empty : Effective empty := by
  apply effective_rule
  apply Run.basic
  intro α Γ f h
  obtain ⟨ha,_,hx⟩ := decode (f := f) h
  have he := (check (f := f) hx).2
  have ho := LabelCells.start (fun z : Refining => z.D) f ha
  apply done_word
  apply (Word.iteEq he (Num.const _ 1) ho (Word.bit _ false)).congr
  intro i
  simp only [Image.bit_eq]
  cases (f i).B.rows.isEmpty <;> rfl

structure Live where
  z : Refining
  head : z.I × z.D.H
  tail : List (z.I × z.D.H)
  source_eq : z.source = head :: tail

namespace Live

variable (w : Live)

def jobs := refineJobs w.z.D.S.base w.z.L w.z.B (w.z.table.run w.z.D.B.f) w.z.e w.head

def action := Jump.tail (queue (refineSaved w.z.D.header) (template w.z.header w.z.child) [] w.jobs)

def first := rule (fun w : Live => w.z.D.B) (fun w => w.z.input) action
  (fun w => w.z.table.requests w.z.D.B.f)

def hold := pair w.z.D.header (template w.z.header w.z.child)

theorem effective : Effective first := by
  have tab := LabelCells.cells (fun w : Live => w.z.D)
    (I := fun w => w.z.I) (J := fun w => w.z.J)
    (M := fun w => w.z.M) (K := fun w => w.z.K) (P := fun w => w.z.P) (Q := fun w => w.z.Q)
    (fun w => w.z.L) (fun w => w.z.B) (fun w => w.z.c) (fun w => w.z.e) (fun w => w.z.small)
  apply effective_rule
  refine ((tab.withSuffix (fun w => w.z.localInput)).withSuffix hold).after ?_ |>.before ?_
  · intro α Γ f h
    obtain ⟨ha,ht,hx⟩ := decode (f := fun i => (f i).z) h
    have hj := cell_jobs (R := fun i => (f i).z.D.S.base) (e := fun i => (f i).z.e)
      (L := fun i => (f i).z.L) (B := fun i => (f i).z.B) (c := fun i => (f i).z.c)
      (writePair ha hx)
    exact writePair (writePair ha ht) (writePair hx hj)
  · intro α Γ f h
    obtain ⟨hs,hr⟩ := readPair h
    obtain ⟨ha,ht⟩ := readPair hs
    have hj := refine_resume (R := fun i => (f i).z.D.S.base) (e := fun i => (f i).z.e)
      (L := fun i => (f i).z.L) (B := fun i => (f i).z.B) (c := fun i => (f i).z.c)
      (u := fun i => (f i).head) (tail := fun i => (f i).tail)
      (c' := fun i => (f i).z.table.run (f i).z.D.B.f) (fun i => (f i).source_eq) hr
    exact queue_word ((Word.bit _ true).append ha) ht hj

end Live

def enter := prepare input tagged (fun B => branch (empty B) (Live.first B))

theorem effective : Effective enter := by
  apply effective_prepare expose
  apply Effective.choose
  · exact @effective_empty
  · exact @Live.effective

end Refining

end GI.Graph.FirstPlans.Frame.Layers.Active.LabelStack
