module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Interpreter.Scope
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Interpreter.Frames
public import GIMachine.First.Quartic.Restriction.Refine
public import GIMachine.First.Quartic.LabelCells.Move

@[expose] public section

/-!
# The refinement instruction

An empty source side returns immediately. Otherwise the input
specifies a rectangle of inherited cells, an ordered transversal
and two subgroup names. The source row of the new low rectangle
is fixed before the target list is traversed.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic GI.RAM.First.Quartic.LabelStack
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label

open GI.RAM.First.Quartic.Restriction

structure Refining (p : Problem) where
  I : Type
  J : Type
  [left : DecidableEq I]
  [right : DecidableEq J]
  L : Side p.H I
  B : Side p.H J
  c : Grid p.H I J
  M : Subgroup p.H
  K : Subgroup p.H
  P : Subgroup p.H
  Q : Subgroup p.H
  e : Refinement M K P Q
  [test : DecidablePred (· ∈ Q)]
  child : Bits

attribute [instance] Refining.left Refining.right Refining.test

local instance equal (p : Problem) : DecidableEq p.H := p.base.injective.decidableEq

namespace Refining

variable {p : Problem} (z : Refining p)

def data := pair (refineData p.base z.e) z.child
def input := pair (header p) (pair z.data (rect p.base z.L z.B z.c))
def localInput := refineInput p.base z.L z.B z.c z.e

abbrev source := (z.L.fragments z.e.reps).rows
abbrev target := (z.B.fragments z.e.reps).rows
abbrev positions := z.source ×ˢ z.target
abbrev job := z.e.lower.cell p.S p.x.r p.x.t p.hd z.L z.B z.c
abbrev table := tabulate (z.L.fragments z.e.reps) (z.B.fragments z.e.reps) z.job

def tagged := z.source.isEmpty :: z.input
def immediate := Jump.done (wire p (if z.B.rows.isEmpty then Orbit.start p.base else none))
def empty := rule (I := Refining) (fun _ => input) (fun _ => immediate) (fun _ _ => [])

structure Selected (p : Problem) where
  z : Refining p
  head : z.I × p.H
  tail : List (z.I × p.H)
  source_eq : z.source = head :: tail

namespace Selected

variable (w : Selected p)

def jobs := refineJobs p.base w.z.L w.z.B (w.z.table.run p.x.f) w.z.e w.head

def action := Jump.tail (queue (refineSaved (header p)) (template (header p) w.z.child) [] w.jobs)

def first := rule (I := Selected) (fun _ w => w.z.input) (fun _ => action)
  (fun p w => w.z.table.requests p.x.f)

end Selected

def enter : Instructions := fun p x a l =>
  ∃ z : Refining p, x = z.input ∧ LabelStack.branch (empty p) (Selected.first p) z.tagged a l

variable {α : Type} {Γ : Context α} {p : α → Problem} {f : ∀ i, Refining (p i)}

theorem decode (k : Access Γ p) (h : Word Γ (fun i => (f i).input)) :
    Word Γ (fun i => header (p i)) ∧
    Word Γ (fun i => template (header (p i)) (f i).child) ∧
    Word Γ (fun i => (f i).localInput) := by
  obtain ⟨hh,hr⟩ := readPair h
  obtain ⟨hd,ht⟩ := readPair hr
  obtain ⟨he,hc⟩ := readPair hd
  exact ⟨hh,template_word hh hc,k.size.put.append (writePair he ht)⟩

theorem check (h : Word Γ (fun i => (f i).localInput)) :
    Num Γ (fun i => Image.bit ((f i).source = [])) ∧
    Num Γ (fun i => Image.bit ((f i).B.rows.isEmpty = true)) :=
  refine_empty (R := fun i => (p i).base) (e := fun i => (f i).e)
    (L := fun i => (f i).L) (B := fun i => (f i).B) (c := fun i => (f i).c) h

theorem expose (k : Access Γ p) (h : Word Γ (fun i => (f i).input)) :
    Word Γ (fun i => (f i).tagged) := by
  have he := (check (f := f) (decode (f := f) k h).2.2).1
  apply ((Word.iteEq he (Num.const _ 1) (Word.bit _ true) (Word.bit _ false)).append h).congr
  intro i
  simp only [Image.bit_eq,tagged]
  cases (f i).source <;> rfl

theorem ready_empty : Ready empty := by
  apply ready_rule
  intro α Γ p k _ f t _ h ht
  have he := (check (f := f) (decode (f := f) k h).2.2).2
  apply Plays.done
  apply Stack.resume_word _ ht
  apply (Word.iteEq he (Num.const _ 1) k.scopeStart (Word.bit _ false)).congr
  intro i
  simp only [Image.bit_eq]
  cases (f i).B.rows.isEmpty <;> rfl

end Refining

end GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

