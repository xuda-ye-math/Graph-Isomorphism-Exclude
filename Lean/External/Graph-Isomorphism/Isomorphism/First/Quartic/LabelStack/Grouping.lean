module

public import Isomorphism.First.Quartic.LabelStack.Rules
public import Isomorphism.First.Quartic.LabelCells.Prepare
public import GIMachine.First.Quartic.LabelStack.Layout
public import GIMachine.First.Quartic.Restriction.Resume

@[expose] public section

/-!
# The two grouping instructions

The first instruction lists all low-side fiber rectangles. Once the
last low-side reply has arrived, the continuation reconstructs the
representative table and tail-calls the high side.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Active.LabelStack

open GI.RAM GI.RAM.First GI.RAM.First.Labels GI.RAM.Formula
open GI.RAM.First.Quartic.LabelStack GI.RAM.First.Quartic.Restriction
open GI.Tables GI.Tables.Label

theorem queue_word {α : Type} {Γ : Context α} {s h r : α → Bits}
    (hs : Word Γ s) (hh : Word Γ h) (hr : Word Γ r) :
    Word Γ (fun i => (Jump.tail (queue (s i) (h i) [] (r i))).word) := by
  have hx := writePair hs (writePair hh (writePair (Word.const _ []) hr))
  exact (Word.const _ [false,true,true,true,false,true]).append
    (Run.Scan.flagged (Num.const _ 0) hr.length hx)

structure Grouping where
  D : Domain
  I : Type
  J : Type
  L : Side D.H I
  B : Side D.H J
  c : Grid D.H I J
  N : Subgroup D.H
  n : Label.Name N
  [test : DecidablePred (· ∈ N)]
  rest : Bits
  low : Bits
  high : Bits

attribute [instance] Grouping.test

namespace Grouping

variable (z : Grouping)

def header := pair z.D.header z.rest

def data := pair (groupData z.D.S.base z.n) (pair z.low z.high)

def input := pair z.header (pair z.data (rect z.D.S.base z.L z.B z.c))

def localInput := groupInput z.D.S.base z.L z.B z.c z.n

def saved := groupSaved z.header z.high z.localInput

def action : Jump := .tail (queue z.saved (template z.header z.low) []
  (groupJobs z.D.S.base z.L z.B z.c z.N))

def enter := rule (fun z : Grouping => z.D.B) input action (fun _ => [])

section

variable {α : Type} {Γ : Context α} {f : α → Grouping}

theorem decode_word {p : α → ℕ} {u n a b t : α → Bits}
    (read : Word Γ u → Num Γ p)
    (h : Word Γ (fun i => pair (u i) (pair (pair (n i) (pair (a i) (b i))) (t i)))) :
    Word Γ (fun i => Codec.nat.put (p i) ++ pair (n i) (t i)) ∧
    Word Γ (fun i => template (u i) (a i)) ∧
    Word Γ (fun i => groupSaved (u i) (b i) (Codec.nat.put (p i) ++ pair (n i) (t i))) := by
  obtain ⟨hh,hr⟩ := readPair h
  have hp := read hh
  obtain ⟨hd,ht⟩ := readPair hr
  obtain ⟨hn,hp'⟩ := readPair hd
  obtain ⟨hl,hu⟩ := readPair hp'
  have hx := hp.put.append (writePair hn ht)
  have hs := (Word.bit Γ false).append (writePair (template_word hh hu) hx)
  exact ⟨hx,template_word hh hl,hs⟩

theorem decode (h : Word Γ (fun i => (f i).input)) :
    Word Γ (fun i => (f i).localInput) ∧
    Word Γ (fun i => template (f i).header (f i).low) ∧ Word Γ (fun i => (f i).saved) :=
  decode_word (p := fun i => (f i).D.B.p) (u := fun i => (f i).header)
    (n := fun i => groupData (f i).D.S.base (f i).n)
    (a := fun i => (f i).low) (b := fun i => (f i).high)
    (t := fun i => rect (f i).D.S.base (f i).L (f i).B (f i).c)
    (fun hh => (LabelCells.read_header (D := fun i => (f i).D) (readPair hh).1).1) h

theorem list_jobs (h : Word Γ (fun i => (f i).localInput)) :
    Word Γ (fun i => groupJobs (f i).D.S.base (f i).L (f i).B (f i).c (f i).N) :=
  group_jobs (R := fun i => (f i).D.S.base) (n := fun i => (f i).n)
    (L := fun i => (f i).L) (B := fun i => (f i).B) (c := fun i => (f i).c) h

end

theorem effective : Effective enter := by
  apply effective_rule
  apply Run.basic
  intro α Γ f h
  obtain ⟨hx,hl,hs⟩ := decode (f := f) h
  exact queue_word hs hl (list_jobs (f := f) hx)

structure Resume where
  z : Grouping
  grid : Grid z.D.H z.I z.J

namespace Resume

variable (w : Resume)

def replies := responses w.z.D.S.base (w.z.L.groups w.z.N) (w.z.B.groups w.z.N) w.grid

def input := pair (pair (template w.z.header w.z.high) w.z.localInput) w.replies

def action : Jump := .tail (start (template w.z.header w.z.high ++
  rect w.z.D.S.base (w.z.L.groups w.z.N) (w.z.B.groups w.z.N) w.grid))

def finish := rule (fun w : Resume => w.z.D.B) input action (fun _ => [])

theorem effective : Effective finish := by
  apply effective_rule
  apply Run.basic
  intro α Γ f h
  obtain ⟨hs,hr⟩ := readPair h
  obtain ⟨hh,hx⟩ := readPair hs
  have ht := group_resume (R := fun i => (f i).z.D.S.base) (n := fun i => (f i).z.n)
    (L := fun i => (f i).z.L) (B := fun i => (f i).z.B)
    (c := fun i => (f i).z.c) (c' := fun i => (f i).grid) (writePair hx hr)
  exact restart_word hh ht

end Resume

end Grouping

end GI.Graph.FirstPlans.Frame.Layers.Active.LabelStack
