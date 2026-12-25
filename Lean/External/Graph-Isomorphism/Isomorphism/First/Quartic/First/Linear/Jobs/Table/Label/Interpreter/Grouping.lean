module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Interpreter.Control
public import GIMachine.First.Quartic.Restriction.Resume

@[expose] public section

/-!
# Group instructions and the representative table

The local header is just the size of the faithful action. The shared
packet is available outside the recursive stack. A low instruction
lists all fibre rectangles. A high instruction resumes using the
framed answers in the same order.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic GI.RAM.First.Quartic.LabelStack
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label

open GI.RAM.First.Quartic.Restriction

def header (p : Problem) := Codec.nat.put p.x.s

abbrev wire (p : Problem) (a : Answer p.H) := Pullback.reply p.base.action a

structure Grouping (p : Problem) where
  I : Type
  J : Type
  L : Side p.H I
  B : Side p.H J
  c : Grid p.H I J
  N : Subgroup p.H
  n : Label.Name N
  [test : DecidablePred (· ∈ N)]
  low : Bits
  high : Bits

attribute [instance] Grouping.test

namespace Grouping

variable {p : Problem} (z : Grouping p)

def data := pair (groupData p.base z.n) (pair z.low z.high)

def input := pair (header p) (pair z.data (rect p.base z.L z.B z.c))

def localInput := groupInput p.base z.L z.B z.c z.n

def saved := groupSaved (header p) z.high z.localInput

def action : Jump := .tail (queue z.saved (template (header p) z.low) []
  (groupJobs p.base z.L z.B z.c z.N))

def enter := rule (I := Grouping) (fun _ => input) (fun _ => action) (fun _ _ => [])

theorem ready : Ready enter := by
  apply ready_rule
  intro α Γ p k _ f t _ h ht
  obtain ⟨hh,hr⟩ := readPair h
  obtain ⟨hd,grid⟩ := readPair hr
  obtain ⟨hn,hb⟩ := readPair hd
  obtain ⟨hl,hu⟩ := readPair hb
  have hx : Word Γ (fun i => (f i).localInput) :=
    k.size.put.append (writePair hn grid)
  have hs := (Word.bit Γ false).append (writePair (template_word hh hu) hx)
  have jobs := group_jobs (R := fun i => (p i).base) (n := fun i => (f i).n)
    (L := fun i => (f i).L) (B := fun i => (f i).B) (c := fun i => (f i).c) hx
  exact Plays.done (Stack.begin_word (queued hs (template_word hh hl) (Word.const _ []) jobs) ht)

structure Resume (p : Problem) where
  z : Grouping p
  grid : Grid p.H z.I z.J

namespace Resume

variable (w : Resume p)

def replies := responses p.base (w.z.L.groups w.z.N) (w.z.B.groups w.z.N) w.grid

def input := pair (pair (template (header p) w.z.high) w.z.localInput) w.replies

def action : Jump := .tail (start (template (header p) w.z.high ++
  rect p.base (w.z.L.groups w.z.N) (w.z.B.groups w.z.N) w.grid))

def finish := rule (I := Resume) (fun _ => input) (fun _ => action) (fun _ _ => [])

theorem ready : Ready finish := by
  apply ready_rule
  intro α Γ p _ _ f t _ h ht
  obtain ⟨hs,hr⟩ := readPair h
  obtain ⟨hh,hx⟩ := readPair hs
  have table := group_resume (R := fun i => (p i).base) (n := fun i => (f i).z.n)
    (L := fun i => (f i).z.L) (B := fun i => (f i).z.B)
    (c := fun i => (f i).z.c) (c' := fun i => (f i).grid) (writePair hx hr)
  exact Plays.done (Stack.begin_word ((Word.const _ [false,false]).append (hh.append table)) ht)

end Resume
end Grouping

end GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

